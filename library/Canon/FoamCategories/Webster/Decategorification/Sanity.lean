import Canon.FoamCategories.Webster.Braiding.Sanity
import Canon.FoamCategories.Webster.Decategorification
import Canon.FoamCategories.Webster.DerivedCategory.Sanity
import Canon.FoamCategories.Webster.Diagram.Sanity
import Canon.Lemmas.FloerLinks.Webster.ClassIndex
import Canon.Lemmas.FloerLinks.Webster.ClassRealised
import Canon.Lemmas.FloerLinks.Webster.Colouring
import Canon.Lemmas.FloerLinks.Webster.CompletionBasis
import Canon.Lemmas.FloerLinks.Webster.DualLowVector
import Canon.Lemmas.FloerLinks.Webster.DiagramFunctor
import Canon.Lemmas.FloerLinks.Webster.EndLines
import Canon.Lemmas.FloerLinks.Webster.TopFunctional
import Canon.Lemmas.CategoryTheory.DiscreteGroupCat
import Canon.Lemmas.FurtherTheory.Webster.CircleValue
import Canon.Lemmas.FurtherTheory.Webster.ClassTriangle
import Canon.Lemmas.FurtherTheory.Webster.Completion
import Canon.Lemmas.FurtherTheory.Webster.InverseParameter
import Canon.Lemmas.FurtherTheory.Webster.SimpleClasses
import Canon.Lemmas.FoamCategories.Webster.WeylModulesSl2
import Canon.Lemmas.KhovanovStudies.WebsterDecategorification.Colouring
import Canon.Lemmas.KhovanovStudies.WebsterDecategorification.LinkHomology
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.FundamentalUnknot
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.TrivialUnknot
import Canon.Lemmas.FurtherNotions.Webster.MinusculeColours
import Canon.Lemmas.FurtherNotions.Webster.SumClass
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraid
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.ShortProofs.Webster.ClassExamples
import Canon.Lemmas.ShortProofs.Webster.OneRedClass
import Canon.Lemmas.Verlinde.RankOneCharacter
import Canon.Models.FurtherNotions.Webster.CrossedCup
import Mathlib.Logic.Denumerable

/-!
# Tests for classes and Reshetikhin–Turaev maps

* A power `q^(n/D)` has its only coefficient at `-n`, there are series with all exponents
  `-j/D`, `j ≥ 0`, of `q`, none with all `j ≤ 0`, and `T + T⁻¹` is invertible.
* The completed module of a row is the completion of its module in the topology in which the powers
  of `q^(-1/D)` tend to zero. The quantum group acts on it, by the source's coproduct for `q⁻¹`.
  Its rank is the product of the ranks of the modules of the ends, for `𝔰𝔩₂` that of the `m + 1`.
* Series in `q^(-1/N)` and in `q^(-1/M)` are the same when they are equal as series with rational
  exponents.
* For the empty sequence the graded dimension of the block is `1`, the ground field has Euler
  characteristic `1` in degree `0`, its shift `(a)[1]` has `-1` in degree `-a`, and its class is
  exactly `1 ⊗ 1`. With one red strand the degrees of the dots give the powers of `q⁻¹`.
* The identity functor gives `k` at `(0, 0)` as homology, `(a)[t]` at `(-t, -a)`. For degrees in any
  unit `1/D` the class of `k(a)[1]` is `-q^(a/D) ⊗ 1`, and there is none if this is no power of
  `q^(1/det C)`.
* The vector of a triple has the right end as first factor, applies `F_i` to what lies on the left
  of the black strand, the left one of two strands first, and is zero with a black strand at the
  left. These vectors span the completed module.
* For `𝔰𝔩₂` the Weyl modules are a choice of the modules of the colours, the weights `0` and `1` are
  minuscule and no others, the data of the ribbon element exist, with `q = T²` and the odd weights
  odd, and there are categories of colours.
* The diagram without slices gives the identity map and the invariant `1`, a positive crossing
  multiplies by `q^⟨λ, μ⟩`, and the circle of the colour `m` of `SL₂` is `(-1)^m [m + 1]`, for the
  vector representation `-(q + q⁻¹)`.
* The cup of the vector representation whose left end runs downward has the class that Webster
  gives the coevaluation, `-(q + q⁻¹)` times the middle vector plus the right one.
* Any braiding and ribbon twist with the values of Lusztig's construction give the same maps.
* A stack of diagrams gives the composite map, isotopic diagrams have one map and one invariant, a
  negative crossing undoes the positive one, both caps of the vector representation send the vector
  of a black strand to `1`, and a circle with a curl has the invariant `T + T⁵`, which is not
  symmetric.
* The graded dimensions are symmetric, every object has a series as its Euler characteristic, and
  the diagram without slices between empty rows gives `k` at `(0, 0)`.
* A class can have all the powers `q^(-2n)`, and on one strand `μ` the ground field has the class
  of the highest weight vector.
* For every finite type there is exactly one choice of the data of the ribbon element, which acts on
  the colour `μ` by `(-1)^(2ρ^∨(μ)) q^(⟨μ, μ⟩ + 2⟨μ, ρ⟩)`. In type `B₂` the sign is not that of
  `2ρ`.
* For every finite type colourings exist; the parameter of the data is no root of unity, so the
  module of a colour is the integral form, two colourings are isomorphic in exactly one way, and
  the dual vector is a highest weight vector of the dual module, whatever reduced word gives it.
  For `𝔰𝔩₃` and the weight `(a, b)` it is `1` on `F₀^(b) F₁^(a + b) F₀^(a) v`.
* A colour is minuscule exactly when it has only the values `-1`, `0`, `1` on the coroots. In type
  `B₂` these are `0` and the weight of the spin module.
* Projective modules have the vectors of their triples as classes, and a complex of sums of their
  shifts has the alternating sum. Every element is a class, classes add up on exact triangles, and
  the class of `X(a)[t]` is that of `X` times `(-1)^t q^(a/D)`: the source's shift `(1)`, by `D`
  units, multiplies it by `q`.
* The block `k[y]/(y^m)` has the graded dimension `∑ q^(-2 d_i a)`, `a < m`. On `k[y]/(y²)` the
  module on which `y` is zero has the class `∑ (-1)^n q^(-2 d_i n)` times the vector of the triple.
* On two strands with one black strand the two simple modules have the classes `F v₁ ⊗ v₀` and
  `v₁ ⊗ F v₀ - q^(-d) F v₁ ⊗ v₀`.
* Over the empty sequence and on the vector representation of `𝔰𝔩₂` every object has exactly one
  class; on `k[y]/(y²)` the vector alone is not the class of the module on which `y` is zero.
* Every functor of a diagram gives the homology of the link and so determines it up to isomorphism.
  It moves with the shifts of the functor, is finite in each degree, and has exactly one Poincaré
  series. That of the unknot of the trivial colour is not zero at `(0, 0)` and is zero in the other
  homological degrees. That of the unknot of the colour `1` of one letter lies in the bidegrees
  `(1, -D d_i)` and `(-1, D d_i)`, with Euler characteristic `-(q + q⁻¹)` for `𝔰𝔩₂`.
* The unknot drawn with one positive crossing, of the trivial colour or of the colour `1` of one
  letter, has a functor, so that the homology is its cohomology. For the trivial colour this is not
  zero at `(0, 0)` and is zero in the other homological degrees. For the colour `1` of `𝔰𝔩₂` it lies
  in the bidegrees `(0, 1)` and `(-2, 5)`.
-/

noncomputable section

namespace FoamCat.WebsterDecategorificationSanity

universe u v

open CategoryTheory Limits

open scoped LaurentPolynomial TensorProduct

open Supplements.Webster KLR KLR.CupCap QuantumGroup Webster
open ShortProofs.WebsterClass (moduleObject)
open TensorProductAlgebra (regularZero)

/-! ### Series -/

/-- The powers of the unit of `T` are the monomials. -/
theorem ofPolynomial_T (n : ℤ) :
    QSeries.ofPolynomial (LaurentPolynomial.T n) = HahnSeries.single (-n) (1 : ℤ) := by
  rw [QSeries.ofPolynomial, LaurentPolynomial.eval₂_T]
  induction n with
  | zero => simp [HahnSeries.single_zero_one]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, Units.val_mk, HahnSeries.single_mul_single, mul_one]
    congr 2
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, Units.inv_mk, Units.val_mk,
      HahnSeries.single_mul_single, mul_one]
    congr 2
    ring

/-- The Laurent monomial `T^n` is the series with the only coefficient `1` at `-n`. -/
theorem coeff_algebraMap_T (n j : ℤ) :
    QSeries.coeff (algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T n)) j =
      if j = -n then 1 else 0 := by
  show HahnSeries.coeff (QSeries.ofPolynomial (LaurentPolynomial.T n)) j = _
  rw [ofPolynomial_T, HahnSeries.coeff_single]
  congr 1

/-- A Laurent series in `q^(-1/N)` as a series with rational exponents of `q⁻¹`. -/
def rationalSeries (N : ℤ) (hN : 0 < N) (f : LaurentSeries ℤ) : HahnSeries ℚ ℤ :=
  HahnSeries.embDomain (OrderEmbedding.ofStrictMono (fun i : ℤ => (i : ℚ) / N) fun _ _ h =>
    div_lt_div_of_pos_right (Int.cast_lt.2 h) (Int.cast_pos.2 hN)) f

/-- Two exponents `i / N` and `j / M` are equal when `i M = j N`. -/
theorem div_eq_div_iff_mul_eq {N M : ℤ} (hN : 0 < N) (hM : 0 < M) (i j : ℤ) :
    (i : ℚ) / N = j / M ↔ i * M = j * N := by
  rw [div_eq_div_iff (Int.cast_ne_zero.2 hN.ne') (Int.cast_ne_zero.2 hM.ne')]
  exact_mod_cast Iff.rfl

/-- Meaning. The coefficients of a series in `q^(-1/N)` and of a series in `q^(-1/M)` are those of
the same series when the two are equal as series with rational exponents. -/
theorem isSameSeries_iff {N M : ℤ} (hN : 0 < N) (hM : 0 < M) (f g : LaurentSeries ℤ) :
    IsSameSeries N M f.coeff g.coeff ↔ rationalSeries N hN f = rationalSeries M hM g := by
  have hf (i : ℤ) : (rationalSeries N hN f).coeff ((i : ℚ) / N) = f.coeff i :=
    HahnSeries.embDomain_coeff (a := i)
  have hg (j : ℤ) : (rationalSeries M hM g).coeff ((j : ℚ) / M) = g.coeff j :=
    HahnSeries.embDomain_coeff (a := j)
  have hf0 (x : ℚ) (hx : ∀ i : ℤ, (i : ℚ) / N ≠ x) : (rationalSeries N hN f).coeff x = 0 :=
    HahnSeries.embDomain_of_notMem_range fun ⟨i, hi⟩ => hx i hi
  have hg0 (x : ℚ) (hx : ∀ j : ℤ, (j : ℚ) / M ≠ x) : (rationalSeries M hM g).coeff x = 0 :=
    HahnSeries.embDomain_of_notMem_range fun ⟨j, hj⟩ => hx j hj
  refine ⟨fun ⟨h, h₁, h₂⟩ => HahnSeries.ext (funext fun x => ?_), fun h => ⟨fun i j hij => ?_,
    fun i hi => ?_, fun j hj => ?_⟩⟩
  · by_cases hx : ∃ i : ℤ, (i : ℚ) / N = x
    · obtain ⟨i, rfl⟩ := hx
      rw [hf]
      by_cases hi : N ∣ i * M
      · obtain ⟨j, hj⟩ := hi
        have hij : i * M = j * N := hj.trans (mul_comm N j)
        rw [(div_eq_div_iff_mul_eq hN hM i j).2 hij, hg, h i j hij]
      · rw [h₁ i hi, hg0]
        exact fun j hj => hi ⟨j, ((div_eq_div_iff_mul_eq hN hM i j).1 hj.symm).trans (mul_comm j N)⟩
    · rw [hf0 x fun i hi => hx ⟨i, hi⟩]
      by_cases hy : ∃ j : ℤ, (j : ℚ) / M = x
      · obtain ⟨j, rfl⟩ := hy
        rw [hg, h₂ j]
        exact fun ⟨i, hi⟩ => hx ⟨i, (div_eq_div_iff_mul_eq hN hM i j).2
          ((mul_comm i M).trans hi.symm)⟩
      · rw [hg0 x fun j hj => hy ⟨j, hj⟩]
  · rw [← hf, ← hg, (div_eq_div_iff_mul_eq hN hM i j).2 hij, h]
  · rw [← hf, h]
    exact hg0 _ fun j hj => hi ⟨j, ((div_eq_div_iff_mul_eq hN hM i j).1 hj.symm).trans
      (mul_comm j N)⟩
  · rw [← hg, ← h]
    exact hf0 _ fun i hi => hj ⟨i, ((div_eq_div_iff_mul_eq hN hM i j).1 hi).symm.trans
      (mul_comm i M)⟩

/-- Meaning. For one and the same unit of the exponents, the coefficients of the same series are
equal. -/
theorem isSameSeries_iff_eq {N : ℤ} (hN : N ≠ 0) (f g : ℤ → ℤ) : IsSameSeries N N f g ↔ f = g := by
  refine ⟨fun h => funext fun i => h.1 i i rfl, ?_⟩
  rintro rfl
  exact ⟨fun i j h => by rw [mul_right_cancel₀ hN h], fun i h => absurd (dvd_mul_left N i) h,
    fun j h => absurd (dvd_mul_left N j) h⟩

/-- Example. The geometric series in `q^(-1/D)` is a series. -/
theorem exists_geometric : ∃ f : QSeries, ∀ j, QSeries.coeff f j = if 0 ≤ j then 1 else 0 := by
  let f : LaurentSeries ℤ := ⟨fun j => if 0 ≤ j then 1 else 0,
    (BddBelow.isWF ⟨0, fun j hj => ?_⟩).isPWO⟩
  · exact ⟨f, fun j => rfl⟩
  · by_contra h
    exact hj (if_neg h)

/-- Non-example. No series has arbitrarily high powers of `q`. -/
theorem not_exists_unbounded : ¬∃ f : QSeries, ∀ j, j ≤ 0 → QSeries.coeff f j = 1 := by
  rintro ⟨f, hf⟩
  have h : (HahnSeries.support (f : LaurentSeries ℤ)).IsWF := (HahnSeries.isPWO_support _).isWF
  have hne : (HahnSeries.support (f : LaurentSeries ℤ)).Nonempty :=
    ⟨0, fun h0 => one_ne_zero ((hf 0 le_rfl).symm.trans h0)⟩
  have hm := h.min_le hne (a := min (h.min hne - 1) 0)
    (fun h0 => one_ne_zero ((hf _ (min_le_right _ _)).symm.trans h0))
  omega

/-- The quantum integer `[2] = T + T⁻¹` is invertible among the series. -/
theorem isUnit_quantumTwo :
    IsUnit (algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))) := by
  show IsUnit (QSeries.ofPolynomial (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)))
  rw [map_add, ofPolynomial_T, ofPolynomial_T, HahnSeries.isUnit_iff]
  have h : (HahnSeries.single (-1 : ℤ) (1 : ℤ)).orderTop <
      (HahnSeries.single (-(-1) : ℤ) (1 : ℤ)).orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero, HahnSeries.orderTop_single one_ne_zero]
    exact WithTop.coe_lt_coe.2 (by norm_num)
  rw [HahnSeries.leadingCoeff_add_eq_left h, HahnSeries.leadingCoeff_of_single]
  exact isUnit_one

section Calculus

open MonoidalCategory RibbonDiagramB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [RightRigidCategory V]

/-- A crossing between no other strands gives the braiding. -/
theorem map_place_crossing (r : TensorCat.RibbonStructure V) (a b : V × Bool) :
    r.tangleCalculus.map (place ([] : List (V × Bool)) []
      (GraphCat.homMk (RibbonDiagramB.crossing (.of a) (.of b)) :
        graphRow [a, b] ⟶ graphRow [b, a])) =
      (β_ (RibbonDiagramB.obj (.of a)) (RibbonDiagramB.obj (.of b))).hom := by
  show (λ_ (obj (.of a) ⊗ obj (.of b))).inv ≫
    (𝟙 (𝟙_ V) ⊗ₘ ((obj (.of a) ◁ (ρ_ (obj (.of b))).inv ≫
        (α_ (obj (.of a)) (obj (.of b)) (𝟙_ V)).inv) ≫
      ((β_ (obj (.of a)) (obj (.of b))).hom ⊗ₘ 𝟙 (𝟙_ V)) ≫
      ((α_ (obj (.of b)) (obj (.of a)) (𝟙_ V)).hom ≫ obj (.of b) ◁ (ρ_ (obj (.of a))).hom))) ≫
      (λ_ (obj (.of b) ⊗ obj (.of a))).hom = _
  simp

/-- A cup of a strand upward on the left, alone: after the half turn the arc is turned by a
crossing and a twist. -/
theorem map_place_cupClass (r : TensorCat.RibbonStructure V) (c : V) :
    r.tangleCalculus.map (place ([] : List (V × Bool)) [] (cupClass c true)) =
      η_ c cᘁ ≫ (β_ cᘁ c).inv ≫ cᘁ ◁ r.twist.inv.app c := by
  show (λ_ (𝟙_ V)).inv ≫
    (𝟙 (𝟙_ V) ⊗ₘ ((λ_ (𝟙_ V)).inv ≫
      ((η_ c cᘁ ≫ (β_ cᘁ c).inv ≫ (𝟙 cᘁ ⊗ₘ r.twist.inv.app c)) ⊗ₘ 𝟙 (𝟙_ V)) ≫
      ((α_ cᘁ c (𝟙_ V)).hom ≫ cᘁ ◁ (ρ_ c).hom))) ≫
      (λ_ (cᘁ ⊗ c)).hom = _
  simp [unitors_inv_equal]
  rw [unitors_equal, Iso.inv_hom_id_assoc]

/-- A cap of a strand upward on the left, alone, gives the evaluation. -/
theorem map_place_capClass (r : TensorCat.RibbonStructure V) (c : V) :
    r.tangleCalculus.map (place ([] : List (V × Bool)) [] (capClass c true)) = ε_ c cᘁ := by
  show (λ_ (cᘁ ⊗ c)).inv ≫
    (𝟙 (𝟙_ V) ⊗ₘ ((cᘁ ◁ (ρ_ c).inv ≫ (α_ cᘁ c (𝟙_ V)).inv) ≫
      (ε_ c cᘁ ⊗ₘ 𝟙 (𝟙_ V)) ≫ (λ_ (𝟙_ V)).hom)) ≫
      (λ_ (𝟙_ V)).hom = _
  simp [unitors_equal]
  rw [unitors_inv_equal, Iso.inv_hom_id, Category.comp_id]

/-- A cap of a strand downward on the left, alone: the arc is turned by a twist and a crossing. -/
theorem map_place_capClass_false (r : TensorCat.RibbonStructure V) (c : V) :
    r.tangleCalculus.map (place ([] : List (V × Bool)) [] (capClass c false)) =
      r.twist.hom.app c ▷ cᘁ ≫ (β_ c cᘁ).hom ≫ ε_ c cᘁ := by
  show (λ_ (c ⊗ cᘁ)).inv ≫
    (𝟙 (𝟙_ V) ⊗ₘ ((c ◁ (ρ_ cᘁ).inv ≫ (α_ c cᘁ (𝟙_ V)).inv) ≫
      (((r.twist.hom.app c ⊗ₘ 𝟙 cᘁ) ≫ (β_ c cᘁ).hom ≫ ε_ c cᘁ) ⊗ₘ 𝟙 (𝟙_ V)) ≫
      (λ_ (𝟙_ V)).hom)) ≫
      (λ_ (𝟙_ V)).hom = _
  simp [unitors_equal]
  rw [unitors_inv_equal, Iso.inv_hom_id, Category.comp_id]

/-- A cup of a strand downward on the left, alone, gives the coevaluation. -/
theorem map_place_cupClass_false (r : TensorCat.RibbonStructure V) (c : V) :
    r.tangleCalculus.map (place ([] : List (V × Bool)) [] (cupClass c false)) = η_ c cᘁ := by
  show (λ_ (𝟙_ V)).inv ≫
    (𝟙 (𝟙_ V) ⊗ₘ ((λ_ (𝟙_ V)).inv ≫
      (η_ c cᘁ ⊗ₘ 𝟙 (𝟙_ V)) ≫
      ((α_ c cᘁ (𝟙_ V)).hom ≫ c ◁ (ρ_ cᘁ).hom))) ≫
      (λ_ (c ⊗ cᘁ)).hom = _
  simp [unitors_inv_equal]
  rw [unitors_equal, Iso.inv_hom_id_assoc]

/-- An inverse crossing between no other strands gives the inverse braiding. -/
theorem map_place_crossingInv (r : TensorCat.RibbonStructure V) (a b : V × Bool) :
    r.tangleCalculus.map (place ([] : List (V × Bool)) []
      (GraphCat.homMk (RibbonDiagramB.crossingInv (.of a) (.of b)) :
        graphRow [b, a] ⟶ graphRow [a, b])) =
      (β_ (RibbonDiagramB.obj (.of a)) (RibbonDiagramB.obj (.of b))).inv := by
  show (λ_ (obj (.of b) ⊗ obj (.of a))).inv ≫
    (𝟙 (𝟙_ V) ⊗ₘ ((obj (.of b) ◁ (ρ_ (obj (.of a))).inv ≫
        (α_ (obj (.of b)) (obj (.of a)) (𝟙_ V)).inv) ≫
      ((β_ (obj (.of a)) (obj (.of b))).inv ⊗ₘ 𝟙 (𝟙_ V)) ≫
      ((α_ (obj (.of a)) (obj (.of b)) (𝟙_ V)).hom ≫ obj (.of a) ◁ (ρ_ (obj (.of b))).hom))) ≫
      (λ_ (obj (.of a) ⊗ obj (.of b))).hom = _
  simp

omit [BraidedCategory V] in
/-- A slice whose ends are given as concatenations is the graph in place. -/
theorem slice_eq_place (L R : List (V × Bool)) {M M' : List (V × Bool)}
    (f : graphRow M ⟶ graphRow M') (h : L ++ (M ++ R) = L ++ (M ++ R))
    (h' : L ++ (M' ++ R) = L ++ (M' ++ R)) : slice f h h' = place L R f := by
  simp [slice]

end Calculus

section Blocks

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] [DecidableEq I] in
/-- Without black strands the graded dimension of the block is `1`. -/
theorem gram_zero {l : ℕ} (ls : Fin l → I → ℕ) (s t : StendhalTriple ls (0 : Multiset I)) :
    gram C Q D ls s t = 1 := by
  have h0 : ∀ j : ℤ, j ≠ 0 → Module.finrank k
      ((grading C Q D ls (0 : Multiset I) j).map (cutMap Q ls s t)) = 0 := fun j hj => by
    have hb : grading C Q D ls (0 : Multiset I) j = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx =>
      TensorProductAlgebra.eq_zero_of_mem_grading_zero _ _ Q ls hj hx
    rw [hb, Submodule.map_bot, finrank_bot]
  have hm : cutMap Q ls s t = LinearMap.id := by
    have := StendhalTriple.subsingleton_zero (lam := ls)
    have h1 : ∀ u : StendhalTriple ls (0 : Multiset I), TensorProductAlgebra.idem Q ls u = 1 :=
      fun u => by rw [← TensorProductAlgebra.sum_idem Q ls, Fintype.sum_subsingleton _ u]
    exact LinearMap.ext fun x => by simp [cutMap, h1]
  have h1 : Module.finrank k ((grading C Q D ls (0 : Multiset I) 0).map (cutMap Q ls s t)) = 1 := by
    have htop : grading C Q D ls (0 : Multiset I) 0 = ⊤ := eq_top_iff.2 fun x _ =>
      TensorProductAlgebra.mem_grading_zero_zero _ _ Q ls x
    rw [hm, Submodule.map_id, htop, finrank_top]
    exact (LinearEquiv.ofBijective
      (Algebra.linearMap k (TensorProductAlgebra Q ls (0 : Multiset I)))
      (TensorProductAlgebra.algebraMap_zero_bijective Q ls)).finrank_eq.symm.trans
      (Module.finrank_self k)
  rw [gram, finsum_eq_single _ 0 fun j hj => by
    rw [h0 j hj]; exact HahnSeries.single_eq_zero, h1]
  exact HahnSeries.single_zero_one

omit [Fintype I] [DecidableEq I] in
/-- One red strand `λ` with one black strand on its right: the graded dimension of the block has
the powers `q^(-2 d_i a)`, `0 ≤ a < λ^i`, and no others, the degrees being those of the dots. -/
theorem coeff_gram_oneStrand (ls : Fin 1 → I → ℕ) (i : I)
    (s : StendhalTriple ls ({i} : Multiset I)) (hs : s.kappa 0 = 0) (m : ℤ) :
    QSeries.coeff (gram C Q D ls s s) m ≠ 0 ↔
      ∃ a : Fin (ls 0 i), 2 * symmetrizer C D i * (a : ℕ) = m := by
  classical
  let G := grading C Q D ls ({i} : Multiset I)
  have hb : ∀ a : Fin (ls 0 i),
      TensorProductAlgebra.dotBasis Q ls i a ∈ G (2 * symmetrizer C D i * (a : ℕ)) := fun a => by
    rw [TensorProductAlgebra.dotBasis_apply]
    exact TensorProductAlgebra.oneDot_pow_mem_grading Q ls i _ _ _
  have hbot : ∀ j : ℤ, (∀ a : Fin (ls 0 i), 2 * symmetrizer C D i * (a : ℕ) ≠ j) → G j = ⊥ := by
    refine fun j hj => (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have h0 : ∀ a, (DirectSum.decompose G (TensorProductAlgebra.dotBasis Q ls i a) j :
        TensorProductAlgebra Q ls ({i} : Multiset I)) = 0 := fun a =>
      DirectSum.decompose_of_mem_ne G (hb a) (hj a)
    rw [← DirectSum.decompose_of_mem_same G hx,
      ← (TensorProductAlgebra.dotBasis Q ls i).sum_repr x, DirectSum.decompose_sum,
      DFinsupp.finsetSum_apply, Submodule.coe_sum]
    exact Finset.sum_eq_zero fun a _ => by
      rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul, h0 a, smul_zero]
  have hid : TensorProductAlgebra.idem Q ls s = 1 := by
    rw [← TensorProductAlgebra.sum_idem Q ls]
    refine (Finset.sum_eq_single s (fun t _ ht => ?_) fun h => absurd (Finset.mem_univ s) h).symm
    refine TensorProductAlgebra.idem_eq_zero_of_isViolated Q ls
      (StendhalTriple.isViolated_of_kappa_ne fun h => ht ?_)
    rw [StendhalTriple.eq_oneRight h, StendhalTriple.eq_oneRight hs]
  have hcut : cutMap Q ls s s = LinearMap.id := LinearMap.ext fun x => by simp [cutMap, hid]
  have hco : ∀ j : ℤ, QSeries.coeff (QSeries.single j
      (Module.finrank k ((G j).map (cutMap Q ls s s)) : ℤ)) m =
        if m = j then (Module.finrank k (G j) : ℤ) else 0 := fun j => by
    show HahnSeries.coeff (HahnSeries.single j _) m = _
    rw [hcut, Submodule.map_id, HahnSeries.coeff_single]
    congr 1
  have hfin : (Function.support fun j : ℤ => QSeries.single j
      (Module.finrank k ((G j).map (cutMap Q ls s s)) : ℤ)).Finite :=
    (Set.finite_range fun a : Fin (ls 0 i) => 2 * symmetrizer C D i * (a : ℕ)).subset
      fun j hj => by_contra fun h => hj (by
        show QSeries.single j _ = 0
        rw [hcut, Submodule.map_id, hbot j fun a e => h ⟨a, e⟩, finrank_bot]
        exact HahnSeries.single_eq_zero)
  have hval : QSeries.coeff (gram C Q D ls s s) m = (Module.finrank k (G m) : ℤ) := by
    let f : QSeries →+ ℤ := HahnSeries.coeff.addMonoidHom m
    show f (∑ᶠ j, _) = _
    rw [f.map_finsum hfin]
    exact ((finsum_congr fun j => (hco j)).trans
      (finsum_eq_single _ m fun j hj => if_neg (Ne.symm hj))).trans (if_pos rfl)
  rw [hval, Nat.cast_ne_zero]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (by rw [hbot m h', finrank_bot])
  · rintro ⟨a, rfl⟩ h
    let b := TensorProductAlgebra.dotBasis Q ls i
    have hr : Module.finrank k
        ((G (2 * symmetrizer C D i * (a : ℕ))).map b.equivFun.toLinearMap) = 0 :=
      (b.equivFun.submoduleMap (G (2 * symmetrizer C D i * (a : ℕ)))).finrank_eq.symm.trans h
    have hS : (G (2 * symmetrizer C D i * (a : ℕ))).map b.equivFun.toLinearMap = ⊥ :=
      Submodule.finrank_eq_zero.1 hr
    exact b.ne_zero a (b.equivFun.map_eq_zero_iff.1
      ((Submodule.eq_bot_iff _).1 hS _ (Submodule.mem_map_of_mem (hb a))))

omit [Fintype I] [DecidableEq I] in
/-- The unit object is the ground field in homological degree `0`. -/
theorem nonempty_unitObject_iso (ls : Fin 0 → I → ℕ) :
    Nonempty (unitObject C Q D ls 0 ≅ (scaledQuasiIso C Q D ls 0).Q.obj
      (WebsterDerivedSanity.single C Q D (regularZero (form C D) (symmetrizer C D) Q ls) 0)) := by
  refine ⟨(scaledQuasiIso C Q D ls 0).Q.mapIso (ObjectProperty.isoMk _
    (HomologicalComplex.Hom.isoOfComponents (fun i => ?_) fun i j _ => ?_))⟩
  · exact if h : i = 0 then
      eqToIso (by subst h; rfl) ≪≫ HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
        (⟨GradedModuleCatB.regular (grading C Q D ls 0), isFiniteDimensional_regular C Q D ls 0⟩ :
          Mod C Q D ls 0) ≪≫ eqToIso (if_pos h).symm
    else IsZero.iso (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)
      (IsZero.of_iso (Limits.IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _)
        (GradedModuleCatB.fdZero k _) GradedModuleCatB.isZero_zeroObj) (eqToIso (if_neg h)))
  · simp [CochainComplex.zeroDiff, WebsterDerivedSanity.single]

omit [Fintype I] [DecidableEq I] in
/-- The ground field in homological degree `0` has Euler characteristic `1` in internal degree
`0` and `0` in the others. -/
theorem eulerCoeff_unitObject (ls : Fin 0 → I → ℕ) (s : StendhalTriple ls (0 : Multiset I))
    (j : ℤ) :
    eulerCoeff C Q D ls s (unitObject C Q D ls 0) j = if j = 0 then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_unitObject_iso C Q D ls
  have hv : ∀ i, Module.finrank k ((cohomology C Q D ls s i j).obj (unitObject C Q D ls 0)) =
      if i = 0 ∧ j = 0 then 1 else 0 := fun i => by
    rw [((cohomology C Q D ls s i j).mapIso e).toLinearEquiv.finrank_eq]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact WebsterDerivedSanity.finrank_cohomology_unit C Q D s 0
    · have := ModuleCat.isZero_iff_subsingleton.1
        ((WebsterDerivedSanity.isZero_cohomology_unit_iff C Q D s 0 i j).2
          (not_and_or.1 h))
      exact Module.finrank_zero_of_subsingleton
  rw [eulerCoeff, finsum_eq_single _ 0 fun i hi => by rw [hv i, if_neg (fun h => hi h.1)]; simp,
    hv 0]
  by_cases hj : j = 0 <;> simp [hj]

omit [Fintype I] [DecidableEq I] in
/-- The shift `(a)[1]` of the ground field has Euler characteristic `-1` in internal degree `-a`:
the cohomological degree gives the sign. -/
theorem eulerCoeff_shift {l : ℕ} (ls : Fin l → I → ℕ) (s : StendhalTriple ls (0 : Multiset I))
    (a j : ℤ) :
    eulerCoeff C Q D ls s ((shift C Q D ls 0 a 1).obj ((scaledQuasiIso C Q D ls 0).Q.obj
      (WebsterDerivedSanity.single C Q D (regularZero (form C D) (symmetrizer C D) Q ls) 0))) j =
      if j = -a then -1 else 0 := by
  let F := fun i => (cohomology C Q D ls s i j).obj ((shift C Q D ls 0 a 1).obj
    ((scaledQuasiIso C Q D ls 0).Q.obj
      (WebsterDerivedSanity.single C Q D (regularZero (form C D) (symmetrizer C D) Q ls) 0)))
  have hz : ∀ i, (i ≠ 0 - 1 ∨ j ≠ -a) → Module.finrank k (F i) = 0 := fun i h => by
    have := ModuleCat.isZero_iff_subsingleton.1
      ((WebsterDerivedSanity.isZero_cohomology_shift_iff C Q D s 0 a 1 i j).2 h)
    exact Module.finrank_zero_of_subsingleton
  show ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (F i) : ℤ) = _
  rw [finsum_eq_single _ (-1) fun i hi => by rw [hz i (Or.inl (by omega))]; simp]
  split_ifs with hj
  · subst hj
    have h1 : Module.finrank k (F (-1)) = 1 := by
      obtain ⟨e⟩ := WebsterDerivedSanity.nonempty_shift_single C Q D
        (regularZero (form C D) (symmetrizer C D) Q ls) 0 a 1
      obtain ⟨e'⟩ := WebsterDerivedSanity.nonempty_cohomology_single C Q D
        (GradedModuleCatB.fdShift (regularZero (form C D) (symmetrizer C D) Q ls) (-a)) s (0 - 1)
        (-a)
      rw [((cohomology C Q D ls s (-1) (-a)).mapIso e ≪≫ e').toLinearEquiv.finrank_eq]
      have := StendhalTriple.subsingleton_zero (lam := ls)
      have hs : TensorProductAlgebra.idem Q ls s = 1 := by
        rw [← TensorProductAlgebra.sum_idem Q ls, Fintype.sum_subsingleton _ s]
      let one : pieceSubspace C Q D ls s (-a)
          (GradedModuleCatB.fdShift (regularZero (form C D) (symmetrizer C D) Q ls) (-a)) :=
        ⟨(1 : TensorProductAlgebra Q ls (0 : Multiset I)), by
          show (1 : TensorProductAlgebra Q ls (0 : Multiset I)) ∈
            grading C Q D ls (0 : Multiset I) (-a - -a)
          rw [sub_self]
          exact TensorProductAlgebra.one_mem_grading Q ls (form C D) (symmetrizer C D),
          (mul_one (TensorProductAlgebra.idem Q ls s)).trans hs⟩
      refine finrank_eq_one one ?_ ?_
      · intro h
        have := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).1.nontrivial
        exact one_ne_zero (α := TensorProductAlgebra Q ls (0 : Multiset I)) (congrArg Subtype.val h)
      · intro x
        obtain ⟨r, hr⟩ := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).2
          (x.1 : TensorProductAlgebra Q ls (0 : Multiset I))
        exact ⟨r, Subtype.ext ((mul_one _).trans hr)⟩
    rw [h1]
    simp
  · rw [hz _ (Or.inr hj)]
    simp

omit [Fintype I] [DecidableEq I] in
/-- The object `k(a)[1]` has Euler characteristic `-1` in internal degree `-a` and `0` in the
others. -/
theorem eulerCoeff_shift_unitObject (ls : Fin 0 → I → ℕ) (a j : ℤ) :
    eulerCoeff C Q D ls (emptyTriple _) ((shiftAll C Q D ls a 1).obj (unitObject C Q D ls) 0) j =
      if j = -a then -1 else 0 := by
  obtain ⟨e⟩ := nonempty_unitObject_iso C Q D ls
  rw [← eulerCoeff_shift C Q D ls (emptyTriple _) a j, eulerCoeff, eulerCoeff]
  refine finsum_congr fun i => ?_
  rw [((cohomology C Q D _ (emptyTriple _) i j).mapIso
    ((shift C Q D _ 0 a 1).mapIso e)).toLinearEquiv.finrank_eq.symm]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The identity functor gives the ground field at `(0, 0)` as homology and nothing else. -/
theorem cohomologyOfUnit_id (ls : Fin 0 → I → ℕ) (i j : ℤ) :
    Module.finrank k (cohomologyOfUnit C Q D (𝟭 (Cat C Q D ls)) i j) =
      if i = 0 ∧ j = 0 then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_unitObject_iso C Q D ls
  rw [cohomologyOfUnit, Functor.id_obj,
    ((cohomology C Q D ls (emptyTriple ls) i j).mapIso e).toLinearEquiv.finrank_eq]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact WebsterDerivedSanity.finrank_cohomology_unit C Q D _ 0
  · have := ModuleCat.isZero_iff_subsingleton.1
      ((WebsterDerivedSanity.isZero_cohomology_unit_iff C Q D (emptyTriple ls) 0 i j).2
        (not_and_or.1 h))
    exact Module.finrank_zero_of_subsingleton

omit [Fintype I] [DecidableEq I] in
/-- Value. The functor `(a)[t]` moves the homology of the identity from `(0, 0)` to `(-t, -a)`. -/
theorem isZero_cohomologyOfUnit_shiftAll (ls : Fin 0 → I → ℕ) (a t i j : ℤ) :
    IsZero (cohomologyOfUnit C Q D (shiftAll C Q D ls a t) i j) ↔ i ≠ -t ∨ j ≠ -a := by
  obtain ⟨e⟩ := nonempty_unitObject_iso C Q D ls
  refine (((cohomology C Q D ls (emptyTriple ls) i j).mapIso
    ((shift C Q D ls 0 a t).mapIso e)).isZero_iff).trans ?_
  rw [WebsterDerivedSanity.isZero_cohomology_shift_iff, zero_sub]

omit [Fintype I] [DecidableEq I] in
/-- Value. A bigraded space is read at a proof, the cohomological degree and the internal degree,
in this order: the ground field moved by `(a)[t]` lies in the degrees `-t` and `-a`. -/
theorem isZero_bigradedSpace_shiftAll (ls : Fin 0 → I → ℕ) (a t i j : ℤ) {P : Prop} (hP : P) :
    let H : BigradedSpace.{max u v} k := Discrete.functor fun p =>
      cohomologyOfUnit C Q D (shiftAll C Q D ls a t) p.1 p.2
    IsZero (H hP i j) ↔ i ≠ -t ∨ j ≠ -a :=
  isZero_cohomologyOfUnit_shiftAll C Q D ls a t i j

section Sequences

variable {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The reflection exchanges `e(s) T e(t)` and `e(t) T e(s)` in each degree, so the graded
dimensions are symmetric. -/
theorem gram_comm (s t : StendhalTriple ls ν) : gram C Q D ls s t = gram C Q D ls t s := by
  let e : TensorProductAlgebra Q ls ν ≃ₗ[k] TensorProductAlgebra Q ls ν :=
    LinearEquiv.ofInvolutive (TensorProductAlgebra.flip Q ls) (TensorProductAlgebra.flip_flip Q ls)
  refine finsum_congr fun j => congrArg (fun m : ℕ => QSeries.single j (m : ℤ)) ?_
  have hflip : ∀ a b : TensorProductAlgebra Q ls ν, e (a * b) = e b * e a := fun a b =>
    TensorProductAlgebra.flip_mul Q ls a b
  have h : ((grading C Q D ls ν j).map (cutMap Q ls s t)).map e.toLinearMap =
      (grading C Q D ls ν j).map (cutMap Q ls t s) := by
    have hc : e.toLinearMap ∘ₗ cutMap Q ls s t = cutMap Q ls t s ∘ₗ e.toLinearMap :=
      LinearMap.ext fun x => by
        show e (TensorProductAlgebra.idem Q ls s * x * TensorProductAlgebra.idem Q ls t) =
          TensorProductAlgebra.idem Q ls t * e x * TensorProductAlgebra.idem Q ls s
        rw [hflip, hflip]
        show TensorProductAlgebra.flip Q ls _ * (_ * TensorProductAlgebra.flip Q ls _) = _
        rw [TensorProductAlgebra.flip_idem, TensorProductAlgebra.flip_idem, mul_assoc]
    rw [← Submodule.map_comp, hc, Submodule.map_comp]
    congr 1
    refine le_antisymm ?_ fun x hx => ⟨e x, TensorProductAlgebra.flip_mem_grading Q ls (form C D)
      (symmetrizer C D) (form_comm C D) hx, TensorProductAlgebra.flip_flip Q ls x⟩
    rintro _ ⟨x, hx, rfl⟩
    exact TensorProductAlgebra.flip_mem_grading Q ls (form C D) (symmetrizer C D) (form_comm C D) hx
  rw [← h]
  exact (e.submoduleMap _).finrank_eq

omit [Fintype I] [DecidableEq I] in
/-- Property (p. 33): an object has a series in `q^(-1/D)` as graded Euler characteristic: the
degrees are bounded below, whereas they need not be bounded above. -/
theorem exists_coeff_eq_eulerCoeff (s : StendhalTriple ls ν)
    (X : ScaledDerivedCategory C Q D ls ν) :
    ∃ f : QSeries, ∀ j, QSeries.coeff f j = eulerCoeff C Q D ls s X j := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  obtain ⟨M, N, h⟩ := K.property
  have hz : ∀ j, j ≤ M - D * N →
      eulerCoeff C Q D ls s ((scaledQuasiIso C Q D ls ν).Q.obj K) j = 0 := fun j hj =>
    finsum_eq_zero_of_forall_eq_zero fun i => by
      have hbot : (K.obj.X i).obj.deg j = ⊥ := h i j <| by
        rcases le_or_gt N i with hi | hi
        · exact Or.inl hi
        · exact Or.inr (by nlinarith [Int.mul_le_mul_of_nonneg_left hi.le (Int.natCast_nonneg D)])
      have hp : IsZero ((piece C Q D ls s j).obj (K.obj.X i)) :=
        ModuleCat.isZero_iff_subsingleton.2 ⟨fun x y => Subtype.ext
          (((AddSubgroup.eq_bot_iff_forall _).1 hbot _ x.2.1).trans
            ((AddSubgroup.eq_bot_iff_forall _).1 hbot _ y.2.1).symm)⟩
      have := ModuleCat.isZero_iff_subsingleton.1
        ((HomologicalComplex.exactAt_iff_isZero_homology _ i).1
          (ShortComplex.exact_of_isZero_X₂ ((((piece C Q D ls s j).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K.obj).sc i) hp))
      show (i.negOnePow : ℤ) * (Module.finrank k ((cohomology C Q D ls s i j).obj
        ((scaledQuasiIso C Q D ls ν).Q.obj K)) : ℤ) = 0
      have : Subsingleton ((cohomology C Q D ls s i j).obj ((scaledQuasiIso C Q D ls ν).Q.obj K)) :=
        this
      rw [Module.finrank_zero_of_subsingleton]
      simp
  let f : LaurentSeries ℤ :=
    ⟨fun j => eulerCoeff C Q D ls s ((scaledQuasiIso C Q D ls ν).Q.obj K) j,
      (BddBelow.isWF ⟨M - D * N, fun j hj => le_of_not_gt fun hlt =>
        Function.mem_support.1 hj (hz j hlt.le)⟩).isPWO⟩
  exact ⟨f, fun j => rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- Example (p. 33). The ground field in the bidegrees `(i, -c i)`, `i ≤ 0`, as in the resolution
of `k` by the `T(-2n)`, has a nonzero Euler characteristic at the degrees `c n`, `n ≥ 0`, and at no
others: its series has powers `q^(-c n / D)` for all `n`, so it is a series in `q^(-1/D)` and in no
ring of series in `q^(1/D)`. -/
theorem exists_eulerCoeff_tower_ne_zero_iff {c : ℤ} (hc : 0 < c) (hD : (D : ℤ) ≤ c)
    (s : StendhalTriple ls (0 : Multiset I)) :
    ∃ X : ScaledDerivedCategory C Q D ls 0, ∀ j,
      eulerCoeff C Q D ls s X j ≠ 0 ↔ ∃ n : ℕ, j = c * n := by
  let K : Cplx C Q D ls 0 := ⟨_, (WebsterDerivedSanity.scaledComplexes_tower_iff C Q D c).2 hD⟩
  have e : ∀ i j, Nonempty ((cohomology C Q D ls s i j).obj ((scaledQuasiIso C Q D ls 0).Q.obj K) ≅
      (piece C Q D ls s j).obj (K.obj.X i)) := fun i j =>
    ⟨(ShortComplex.HomologyData.ofZeros
      ((((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj).sc i)
        ((piece C Q D ls s j).map_zero _ _) ((piece C Q D ls s j).map_zero _ _)).left.homologyIso⟩
  have hz : ∀ i j : ℤ, ¬(i ≤ 0 ∧ j = -(c * i)) →
      Module.finrank k ((cohomology C Q D ls s i j).obj
        ((scaledQuasiIso C Q D ls 0).Q.obj K)) = 0 := fun i j hi => by
    obtain ⟨e⟩ := e i j
    rw [e.toLinearEquiv.finrank_eq]
    have hb : (K.obj.X i).obj.deg j = ⊥ := by
      show (if i ≤ 0 then GradedModuleCatB.fdShift (regularZero (form C D) (symmetrizer C D) Q ls)
        (-(c * i)) else GradedModuleCatB.fdZero k _).obj.deg j = ⊥
      by_cases h : i ≤ 0
      · rw [if_pos h, GradedModuleCatB.fdShift_obj_deg_eq_bot_iff]
        exact TensorProductAlgebra.regularZero_deg_of_ne (form C D) (symmetrizer C D) Q ls
          fun h' => hi ⟨h, by linarith⟩
      · rw [if_neg h]
        rfl
    have : Subsingleton ((piece C Q D ls s j).obj (K.obj.X i)) :=
      ⟨fun x y => Subtype.ext (((AddSubgroup.eq_bot_iff_forall _).1 hb _ x.2.1).trans
        ((AddSubgroup.eq_bot_iff_forall _).1 hb _ y.2.1).symm)⟩
    exact Module.finrank_zero_of_subsingleton
  refine ⟨(scaledQuasiIso C Q D ls 0).Q.obj K, fun j => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hj
    refine h (finsum_eq_zero_of_forall_eq_zero fun i => ?_)
    rw [hz i j fun ⟨hi, h'⟩ => hj ⟨i.natAbs, by
      rw [h', Int.ofNat_natAbs_of_nonpos hi, mul_neg]⟩, Nat.cast_zero, mul_zero]
  rintro ⟨n, rfl⟩
  have h1 : Module.finrank k ((cohomology C Q D ls s (-(n : ℤ)) (c * n)).obj
      ((scaledQuasiIso C Q D ls 0).Q.obj K)) ≠ 0 := by
    obtain ⟨e⟩ := e (-(n : ℤ)) (c * n)
    have hK : K.obj.X (-(n : ℤ)) = GradedModuleCatB.fdShift
        (regularZero (form C D) (symmetrizer C D) Q ls) (-(c * -(n : ℤ))) :=
      if_pos (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n))
    rw [(e ≪≫ (piece C Q D ls s (c * n)).mapIso (eqToIso hK)).toLinearEquiv.finrank_eq]
    have := StendhalTriple.subsingleton_zero (lam := ls)
    have hs : TensorProductAlgebra.idem Q ls s = 1 := by
      rw [← TensorProductAlgebra.sum_idem Q ls, Fintype.sum_subsingleton _ s]
    let one : pieceSubspace C Q D ls s (c * n) (GradedModuleCatB.fdShift
        (regularZero (form C D) (symmetrizer C D) Q ls) (-(c * -(n : ℤ)))) :=
      ⟨(1 : TensorProductAlgebra Q ls (0 : Multiset I)), by
        show (1 : TensorProductAlgebra Q ls (0 : Multiset I)) ∈
          grading C Q D ls (0 : Multiset I) (c * n - -(c * -(n : ℤ)))
        rw [show c * (n : ℤ) - -(c * -(n : ℤ)) = 0 by ring]
        exact TensorProductAlgebra.one_mem_grading Q ls (form C D) (symmetrizer C D),
        (mul_one (TensorProductAlgebra.idem Q ls s)).trans hs⟩
    have hne : one ≠ 0 := fun h => by
      have := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).1.nontrivial
      exact one_ne_zero (α := TensorProductAlgebra Q ls (0 : Multiset I)) (congrArg Subtype.val h)
    have h2 : Module.finrank k ((piece C Q D ls s (c * n)).obj (GradedModuleCatB.fdShift
        (regularZero (form C D) (symmetrizer C D) Q ls) (-(c * -(n : ℤ))))) = 1 := by
      refine finrank_eq_one one hne fun x => ?_
      obtain ⟨r, hr⟩ := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).2
        (x.1 : TensorProductAlgebra Q ls (0 : Multiset I))
      exact ⟨r, Subtype.ext ((mul_one _).trans hr)⟩
    rw [h2]
    exact Nat.one_ne_zero
  rw [eulerCoeff, finsum_eq_single _ (-(n : ℤ)) fun i hi => by
    rw [hz i _ fun ⟨_, h⟩ => hi (mul_left_cancel₀ hc.ne' (by linarith)), Nat.cast_zero, mul_zero]]
  exact mul_ne_zero (Units.ne_zero _) (by exact_mod_cast h1)

end Sequences

/-- Value. For the diagram without slices between empty rows the homology is `k` at `(0, 0)`. -/
theorem linkHomology_nil (w : List I) [NeZero D] (r : Fin 0 → (I → ℕ) × Bool) (i j : ℤ) :
    Module.finrank k ((linkHomology C w Q D (.nil r)).obj ⟨i, j⟩) =
      if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [← cohomologyOfUnit_id C Q D (labels C w r) i j]
  exact (nonempty_linkHomology_iso C w Q D _ (.nil r (𝟭 _) (Iso.refl _)) i
    j).some.toLinearEquiv.finrank_eq

end Blocks

/-- The only sequence of one black strand labelled `i`. -/
theorem ofFn_seq_singleton {I : Type u} {l : ℕ} {ls : Fin l → I → ℕ} {i : I}
    (t : StendhalTriple ls ({i} : Multiset I)) : List.ofFn t.seq.1 = [i] := by
  have h' : ((List.ofFn t.seq.1 : List I) : Multiset I) = {i} :=
    (Fin.univ_val_map t.seq.1).symm.trans t.seq.2
  exact Multiset.coe_eq_singleton.1 h'

section Actions

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {q : ℤ[T;T⁻¹]ˣ} (i : I)
  (X : LusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q)

/-- The action of `F_i`. -/
def actF : Module.End ℤ[T;T⁻¹] X.V :=
  X.ρ (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum _ q i 1)

/-- The action of `K_i`. -/
def actK : Module.End ℤ[T;T⁻¹] X.V :=
  X.ρ (RestrictedUq.K _ _ q ((ReductiveDatum.simplyConnected C hC hN).latticeDatum.root i))

/-- The action of `K_i⁻¹`, in the part of `K_i` for the parameter `q⁻¹`. -/
def inverseK : Module.End ℤ[T;T⁻¹] X.V :=
  X.ρ (RestrictedUq.K _ _ q (-(ReductiveDatum.simplyConnected C hC hN).latticeDatum.root i))

/-- The action of `E_i K_i⁻¹`, in the part of `E_i` for the parameter `q⁻¹`. -/
def inverseE : Module.End ℤ[T;T⁻¹] X.V :=
  X.ρ (RestrictedUq.E (ReductiveDatum.simplyConnected C hC hN).latticeDatum _ q i 1) ∘ₗ
    inverseK i X

/-- The action of `K_i F_i`, in the part of `F_i` for the parameter `q⁻¹`. -/
def inverseF : Module.End ℤ[T;T⁻¹] X.V :=
  actK i X ∘ₗ actF i X

/-- A vector of the module of a row as the vector `1 ⊗ v` of the completed module. -/
def toCompletion {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w) {n : ℕ}
    (r : Fin n → (I → ℕ) × Bool) (v : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V) :
    Completion col r :=
  (1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] v

end Actions

section Colours

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ)
  [Fact (IsParameterPolynomials C Q)]

/-- The powers of the root of `q` are the powers of the variable. -/
theorem qRoot_zpow_eq (n : ℤ) :
    ((S.datum.qRoot ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T n := by
  induction n with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, S.qRoot_eq, LaurentPolynomial.T_add]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, LaurentPolynomial.T_sub]
    congr 1
    exact Units.inv_eq_of_mul_eq_one_right (by
      rw [S.qRoot_eq, ← LaurentPolynomial.T_add]; simp)

/-- The data determine `q`: it is `T` to the power of the determinant of the Cartan matrix. -/
theorem STData_q : (S.q : ℤ[T;T⁻¹]) = LaurentPolynomial.T C.index := by
  rw [← qRoot_zpow_eq (S := S), ← S.denom_eq, S.datum.qRoot_zpow]

/-- Property (p. 75). The ribbon element acts on the module of the colour `μ` by
`(-1)^(2ρ^∨(μ)) q^(⟨μ, μ⟩ + 2⟨μ, ρ⟩)`. -/
theorem twist_colour (μ : I → ℕ) (v : (col.obj μ).obj.V) :
    let L := S.datum.laurentRibbon S.qRoot_eq
    let : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) :=
      L.braided
    (L.twist.hom.app (col.obj μ)).hom.1 v =
      ((-1) ^ twoRhoCheck C w μ * LaurentPolynomial.T
        (C.scaledWeightForm (fun i => (μ i : ℤ)) (fun i => (μ i : ℤ)) +
          C.index * KLR.CupCap.twoRho C w μ) : ℤ[T;T⁻¹]) • v := by
  intro L _
  let G := ReductiveDatum.simplyConnected C hC hN
  let x : I → ℤ := fun i => (μ i : ℤ)
  have hexp : S.datum.form x (x + G.twoRho) =
      C.scaledWeightForm x x + C.index * KLR.CupCap.twoRho C w μ := by
    rw [map_add, S.form_eq, ← FloerLinks.Webster.twoRhoCoweight_natCast S μ, ← S.denom_eq,
      ReductiveDatum.twoRho, map_sum, ReductiveDatum.twoRhoCoweight_apply, Finset.mul_sum]
    refine congrArg (C.scaledWeightForm x x + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, S.datum.form_root, smul_eq_mul, ReductiveDatum.rootPairing,
      AddMonoidHom.smul_apply, smul_eq_mul]
    ring
  have hvec := (S.datum.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent
    S.qRoot_eq).exists.choose_spec.2.2 (col.obj μ) x (col.vec μ) (col.vec_mem μ) (col.E_vec μ)
  obtain ⟨a, rfl⟩ := col.generated μ v
  refine (LinearMap.congr_fun ((L.twist.hom.app (col.obj μ)).hom.2.1 a) (col.vec μ)).trans ?_
  refine (congrArg ((col.obj μ).obj.ρ a) hvec).trans ((map_smul _ _ _).trans ?_)
  refine congrArg (fun c : ℤ[T;T⁻¹] => c • (col.obj μ).obj.ρ a (col.vec μ)) ?_
  show (((-1) ^ (S.datum.parity x).val * S.datum.qRoot ^ S.datum.form x (x + G.twoRho) :
    ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = _
  rw [hexp, Units.val_mul, qRoot_zpow_eq, S.parity_eq, ZMod.val_natCast, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, ← neg_one_pow_eq_pow_mod_two]

/-- The diagram without slices gives the identity map. -/
theorem rtMap_nil {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (x : Completion col r) :
    rtMap col (.nil r) x = x := by
  have h : rtHom col (.nil r) = LinearMap.id := by
    unfold rtHom
    exact congrArg (fun f : RibbonDiagramB.obj (rowObj col.obj r) ⟶
      RibbonDiagramB.obj (rowObj col.obj r) => f.hom.1) (CategoryTheory.Functor.map_id _ _)
  rw [rtMap, h, LinearMap.baseChange_id]
  rfl

/-- Value. A positive crossing of upward strands multiplies the tensor of the highest weight
vectors by `q^⟨λ, μ⟩`, that is by `T` to the power of the scaled form, and exchanges them: the
braiding is not the inverse one. -/
theorem rtMap_crossing (μ ν : I → ℕ) :
    rtMap col (.positive ![(μ, true), (ν, true)] 0 (.nil _))
        ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] (col.vec ν ⊗ₜ[ℤ[T;T⁻¹]] col.vec μ) :
          Completion col ![(μ, true), (ν, true)]) =
      (algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T
          (C.scaledWeightForm (fun i => (ν i : ℤ)) fun i => (μ i : ℤ))) ⊗ₜ[ℤ[T;T⁻¹]]
        (col.vec μ ⊗ₜ[ℤ[T;T⁻¹]] col.vec ν) :
          Completion col (![(μ, true), (ν, true)] ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹)) := by
  let L := S.datum.laurentRibbon S.qRoot_eq
  let : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) :=
    L.braided
  have hmap : rtHom col (.positive ![(μ, true), (ν, true)] 0 (.nil _)) =
      (β_ (col.obj ν) (col.obj μ)).hom.hom.1 := by
    refine (congrArg (fun f : MonoidalCategoryStruct.tensorObj (col.obj ν) (col.obj μ) ⟶
      MonoidalCategoryStruct.tensorObj (col.obj μ) (col.obj ν) => f.hom.1) ?_).trans
      (congrArg (fun f : MonoidalCategoryStruct.tensorObj (col.obj ν) (col.obj μ) ⟶
        MonoidalCategoryStruct.tensorObj (col.obj μ) (col.obj ν) => f.hom.1)
      (map_place_crossing (TensorCat.RibbonStructure.mk L.twist L.isRibbon) (col.obj ν, true)
        (col.obj μ, true)))
    exact congrArg _ ((Category.comp_id _).trans (slice_eq_place [] [] _ _ _))
  have hc : rtHom col (.positive ![(μ, true), (ν, true)] 0 (.nil _))
      (col.vec ν ⊗ₜ[ℤ[T;T⁻¹]] col.vec μ) =
        (LaurentPolynomial.T (C.scaledWeightForm (fun i => (ν i : ℤ)) fun i => (μ i : ℤ)) :
          ℤ[T;T⁻¹]) • (col.vec μ ⊗ₜ[ℤ[T;T⁻¹]] col.vec ν) := by
    rw [hmap]
    refine (((S.datum.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent
      S.qRoot_eq).exists.choose_spec.1 (col.obj ν) (col.obj μ) _ _ _ _ (col.vec_mem ν)
        (col.vec_mem μ) (col.E_vec ν))).trans ?_
    congr 1
    show ((S.datum.qRoot ^ S.datum.form _ _ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = _
    rw [S.form_eq, qRoot_zpow_eq]
  show LinearMap.baseChange QSeries _ _ = _
  refine (LinearMap.baseChange_tmul (A := QSeries) _ _ _).trans
    ((congrArg (fun z => (1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] z) hc).trans ?_)
  exact (TensorProduct.smul_tmul _ _ _).symm.trans
    (congrArg (· ⊗ₜ[ℤ[T;T⁻¹]] _) (Algebra.algebraMap_eq_smul_one _).symm)

/-- Property. The map does not depend on how the braiding and the twist are chosen: any braiding
and any ribbon twist with the values of Lusztig's construction on highest weight vectors give the
same map of every diagram. -/
theorem rtMap_eq_of_values {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    (T : Diagram r s)
    (R : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q))
    (θ : 𝟭 (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) ≅ 𝟭 _)
    (hR : letI := R; FreeLusztigRep.IsRMatrixBraiding S.datum)
    (hθ : letI := R; FreeLusztigRep.IsRibbonTwist S.datum θ) :
    rtMap col T = LinearMap.baseChange QSeries
      (letI := R; ((TensorCat.RibbonStructure.mk θ hθ.1).tangleCalculus.map
        (T.tangleClass col.obj)).hom.1) := by
  let hu := S.datum.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent S.qRoot_eq
  obtain ⟨hb, ht⟩ := Prod.ext_iff.1 (hu.unique (y₁ := (R, θ)) ⟨hR, hθ⟩ hu.exists.choose_spec)
  subst hb ht
  rfl

/-- The empty link has invariant `1`. -/
theorem linkInvariant_nil (r : Fin 0 → (I → ℕ) × Bool) :
    linkInvariant col (.nil r) = 1 := by
  have h : rtHom col (.nil r) = LinearMap.id := by
    unfold rtHom
    exact congrArg (fun f : RibbonDiagramB.obj (rowObj col.obj r) ⟶
      RibbonDiagramB.obj (rowObj col.obj r) => f.hom.1) (CategoryTheory.Functor.map_id _ _)
  rw [linkInvariant, h]
  exact map_one _

/-- Property. A stack of diagrams gives the composite of their maps. -/
theorem rtMap_append {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    {t : Fin p → (I → ℕ) × Bool} (T : Diagram r s) (T' : Diagram s t) :
    rtMap col (T.append T') = (rtMap col T').comp (rtMap col T) := by
  have h : rtHom col (T.append T') = rtHom col T' ∘ₗ rtHom col T := by
    simp only [rtHom, WebsterDiagramSanity.tangleClass_append]
    let L := S.datum.laurentRibbon S.qRoot_eq
    let : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) :=
      L.braided
    exact congrArg (fun f => f.hom.1)
      ((TensorCat.RibbonStructure.mk L.twist L.isRibbon).tangleCalculus.map_comp
        (T.tangleClass col.obj) (T'.tangleClass col.obj))
  rw [rtMap, rtMap, rtMap, h, LinearMap.baseChange_comp]
  rfl

/-- Property. Diagrams of isotopic tangles have the same map. -/
theorem rtMap_eq_of_isotopic {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    (T T' : Diagram r s) (h : T.Isotopic col.obj T') : rtMap col T = rtMap col T' := by
  have e : rtHom col T = rtHom col T' := by
    unfold rtHom
    exact congrArg (fun f : RibbonDiagramB.obj (rowObj col.obj r) ⟶
      RibbonDiagramB.obj (rowObj col.obj s) => f.hom.1) (congrArg _ h)
  rw [rtMap, rtMap, e]

/-- Property (p. 83). The map of a negative crossing undoes that of the positive one. -/
theorem rtMap_positive_negative {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    (x : Completion col r) :
    rtMap col (.positive r i (.negative r i (.nil r))) x = x :=
  (LinearMap.congr_fun (rtMap_eq_of_isotopic col _ _
    (WebsterDiagramSanity.isotopic_positive_negative col.obj r i (.nil r))) x).trans
    (rtMap_nil col r x)

/-- Property. Diagrams of isotopic links have the same invariant. -/
theorem linkInvariant_eq_of_isotopic {r r' : Fin 0 → (I → ℕ) × Bool} (L L' : Diagram r r')
    (h : L.Isotopic col.obj L') : linkInvariant col L = linkInvariant col L' := by
  rw [Diagram.Isotopic] at h
  simp only [linkInvariant, rtHom, h]

/-- Property. For the empty row the completion is the ring of series. -/
theorem bijective_tmul_one_empty (r : Fin 0 → (I → ℕ) × Bool) :
    Function.Bijective fun a : QSeries => (a ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col r) :=
  (TensorProduct.rid ℤ[T;T⁻¹] QSeries).symm.bijective

/-- Property. An endomorphism of the module of a colour that fixes its vector is the identity:
the vector generates, so an isomorphism between two choices that carries one vector to the other
is the only one. -/
theorem eq_id_of_vec_fixed (μ : I → ℕ) (f : col.obj μ ⟶ col.obj μ)
    (hf : f.hom.1 (col.vec μ) = col.vec μ) (v : (col.obj μ).obj.V) : f.hom.1 v = v := by
  obtain ⟨a, rfl⟩ := col.generated μ v
  exact (LinearMap.congr_fun (f.hom.2.1 a) (col.vec μ)).trans
    (congrArg ((col.obj μ).obj.ρ a) hf)

/-- Without red strands the vector of the empty triple is `1` and the others are `0`. -/
theorem projectiveVector_empty (r : Fin 0 → (I → ℕ) × Bool) {ν : Multiset I}
    (t : StendhalTriple (labels C w r) ν) :
    projectiveVector col r t = if Multiset.card ν = 0 then (1 : ℤ[T;T⁻¹]) else 0 := by
  have hk : kappaOrCard t 0 = Multiset.card ν := dif_neg (Nat.lt_irrefl 0)
  unfold projectiveVector
  by_cases h : Multiset.card ν = 0
  · rw [if_pos h]
    exact (if_pos (hk.trans h)).trans rfl
  · rw [if_neg h]
    exact if_neg (by rwa [hk])

/-- For the empty sequence the class of an object is the series of the Euler characteristics of
its block without black strands. -/
theorem isClass_empty_iff (r : Fin 0 → (I → ℕ) × Bool) (X : Cat C Q D (labels C w r)) (f : QSeries)
    (hf : IsSameSeries C.index D (QSeries.coeff f)
      (eulerCoeff C Q D (labels C w r) (emptyTriple _) (X 0)))
    (x : Completion col r) :
    IsClass Q D col X x ↔ x = (f ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col r) := by
  classical
  have hu := StendhalTriple.subsingleton_zero (lam := labels C w r)
  have hpv : ∀ (ν : Multiset I), ν ≠ 0 → ∀ t : StendhalTriple (labels C w r) ν,
      projectiveVector col r t = 0 := fun ν hν t =>
    (projectiveVector_empty col r t).trans (if_neg (fun h => hν (Multiset.card_eq_zero.1 h)))
  have hpv0 : ∀ t : StendhalTriple (labels C w r) (0 : Multiset I),
      projectiveVector col r t = (1 : ℤ[T;T⁻¹]) := fun t =>
    (projectiveVector_empty col r t).trans (if_pos rfl)
  have hsum : ∀ (a : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries),
      (∑ᶠ ν, ∑ᶠ t, (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r)) =
        (a 0 (emptyTriple _) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col r) := fun a => by
    rw [finsum_eq_single _ 0 fun ν hν => finsum_eq_zero_of_forall_eq_zero fun t => by
        rw [hpv ν hν t]; exact TensorProduct.tmul_zero _ _,
      finsum_eq_single _ (emptyTriple _) fun t ht => absurd (Subsingleton.elim t _) ht, hpv0]
  constructor
  · rintro ⟨a, -, hco, rfl⟩
    have h := hco 0 (emptyTriple _)
    rw [finsum_eq_single _ (emptyTriple _) fun t ht => absurd (Subsingleton.elim t _) ht,
      gram_zero, mul_one] at h
    have ha : a 0 (emptyTriple _) = f := HahnSeries.ext (funext (eq_of_isSameSeries h hf))
    rw [hsum, ha]
  · rintro rfl
    refine ⟨fun ν _ => if ν = 0 then f else 0, ?_, fun ν s => ?_, ?_⟩
    · exact (Set.finite_singleton 0).subset fun ν ⟨t, ht⟩ => by
        by_contra h
        exact ht (if_neg h)
    · by_cases hν : ν = 0
      · subst hν
        rw [Subsingleton.elim s (emptyTriple _), finsum_eq_single _ (emptyTriple _)
          fun t ht => absurd (Subsingleton.elim t _) ht]
        simpa only [if_pos, gram_zero, mul_one] using hf
      · have hz (j : ℤ) : eulerCoeff C Q D (labels C w r) s (X ν) j = 0 :=
          finsum_eq_zero_of_forall_eq_zero fun i => by
            obtain ⟨K, hK⟩ := (Localization.Construction.objEquiv
              (scaledQuasiIso C Q D (labels C w r) ν)).surjective (X ν)
            have hK' : X ν = (scaledQuasiIso C Q D (labels C w r) ν).Q.obj K := hK.symm
            rw [hK']
            have := ModuleCat.isZero_iff_subsingleton.1
              (WebsterDerivedSanity.isZero_cohomology_of_isViolated C Q D (s := s)
                ⟨⟨0, Multiset.card_pos.2 hν⟩, fun m => m.elim0⟩ i j K)
            rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
        rw [finsum_eq_zero_of_forall_eq_zero fun t => by simp only [if_neg hν, zero_mul]]
        exact ⟨fun _ j _ => (hz j).symm, fun _ _ => rfl, fun j _ => hz j⟩
    · rw [hsum, if_pos rfl]

/-- The class of the ground field is `1 ⊗ 1` and nothing else, whatever the unit of the degrees. -/
theorem isClass_unitObject_iff [NeZero D] (r : Fin 0 → (I → ℕ) × Bool) (x : Completion col r) :
    IsClass Q D col (unitObject C Q D (labels C w r)) x ↔
      x = ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col r) := by
  refine isClass_empty_iff col Q D r _ 1 (isSameSeries_one (C.index_ne_zero hC)
    (Int.natCast_ne_zero.2 (NeZero.ne D)) (fun i => ?_) fun _ => eulerCoeff_unitObject ..) x
  exact (HahnSeries.coeff_one (Γ := ℤ) (R := ℤ)).trans (by congr)

/-- Value. The class of `k(a)[1]` is `-q^(a/D) ⊗ 1`, a power of the variable `T = q^(1/det C)`. -/
theorem isClass_shift_unitObject_iff [NeZero D] (r : Fin 0 → (I → ℕ) × Bool) {a b : ℤ}
    (hab : a * C.index = b * D) (x : Completion col r) :
    IsClass Q D col ((shiftAll C Q D (labels C w r) a 1).obj (unitObject C Q D _)) x ↔
      x = ((-algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T b)) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) :
        Completion col r) := by
  refine isClass_empty_iff col Q D r _ _ (isSameSeries_shift (c := -1) (isSameSeries_one
    (C.index_ne_zero hC) (Int.natCast_ne_zero.2 (NeZero.ne D)) (fun _ => rfl) fun _ => rfl) hab
    (fun i => ?_) fun j => ?_) x
  · rw [show QSeries.coeff (-algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T b)) i =
      -QSeries.coeff (algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T b)) i from rfl,
      coeff_algebraMap_T, neg_one_mul, if_congr eq_neg_iff_add_eq_zero rfl rfl]
  · rw [eulerCoeff_shift_unitObject, mul_ite, mul_one, mul_zero,
      if_congr eq_neg_iff_add_eq_zero rfl rfl]

/-- Non-example. If `q^(a/D)` is no power of `q^(1/det C)`, then `k(a)[1]` has no class. -/
theorem not_isClass_shift_unitObject (r : Fin 0 → (I → ℕ) × Bool) {a : ℤ}
    (ha : ¬(D : ℤ) ∣ a * C.index) (x : Completion col r) :
    ¬IsClass Q D col ((shiftAll C Q D (labels C w r) a 1).obj (unitObject C Q D _)) x := by
  rintro ⟨_, -, h, -⟩
  have h0 := (h 0 (emptyTriple _)).2.2 (-a) (by rwa [neg_mul, dvd_neg])
  rw [eulerCoeff_shift_unitObject, if_pos rfl] at h0
  exact absurd h0 (by decide)

/-- Example (p. 33). An object of `𝒱^∅` whose class has all the powers `q^(-2n)`: classes are
series in `q^(-1/det C)`, in general in no ring of series in `q^(1/det C)`. -/
theorem exists_isClass_unbounded (hD : (D : ℤ) = C.index) (r : Fin 0 → (I → ℕ) × Bool) :
    ∃ (X : Cat C Q D (labels C w r)) (f : QSeries),
      IsClass Q D col X (f ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col r) ∧
        ∀ n : ℕ, QSeries.coeff f (2 * C.index * n) ≠ 0 := by
  have hi := C.index_pos hC
  obtain ⟨X, hX⟩ := exists_eulerCoeff_tower_ne_zero_iff C Q D (c := 2 * D) (by omega) (by omega)
    (emptyTriple (labels C w r))
  obtain ⟨f, hf⟩ := exists_coeff_eq_eulerCoeff C Q D (emptyTriple (labels C w r)) X
  refine ⟨Function.update (unitObject C Q D (labels C w r)) 0 X, f,
    (isClass_empty_iff col Q D r _ f ?_ _).2 rfl, fun n => ?_⟩
  · rw [Function.update_self, hD]
    exact (isSameSeries_self_iff hi.ne').2 hf
  · rw [hf]
    exact (hX _).2 ⟨n, by rw [hD]⟩

/-- With one red strand and one black strand on its right the vector is `F_i v`. -/
theorem projectiveVector_right (μ : I → ℕ) (i : I)
    (t : StendhalTriple (labels C w ![(μ, true)]) ({i} : Multiset I)) (ht : (t.kappa 0 : ℕ) = 0) :
    projectiveVector col ![(μ, true)] t =
      (col.obj μ).obj.ρ (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum
        ℤ[T;T⁻¹] S.q i 1) (col.vec μ) := by
  have h0 : kappaOrCard t 0 = 0 := (dif_pos Nat.one_pos).trans ht
  have h1 : blacksAfter t 0 = [i] := by
    rw [blacksAfter, h0, kappaOrCard, dif_neg (by omega)]
    show ((List.ofFn t.seq.1).drop 0).take 1 = [i]
    rw [ofFn_seq_singleton]
    rfl
  unfold projectiveVector
  refine (if_pos h0).trans ?_
  show applyF (col.obj μ).obj (blacksAfter t 0) (col.vec μ) = _
  rw [h1]
  rfl

/-- With one red strand and no black strand the vector is the highest weight vector. -/
theorem projectiveVector_none (μ : I → ℕ)
    (t : StendhalTriple (labels C w ![(μ, true)]) (0 : Multiset I)) :
    projectiveVector col ![(μ, true)] t = col.vec μ := by
  have ht : (t.kappa 0 : ℕ) = 0 := by
    have := (t.kappa 0).isLt
    simp only [Multiset.card_zero] at this
    omega
  have h0 : kappaOrCard t 0 = 0 := (dif_pos Nat.one_pos).trans ht
  have h1 : blacksAfter t 0 = [] := by
    refine List.eq_nil_of_length_eq_zero ?_
    rw [blacksAfter]
    simp
  unfold projectiveVector
  refine (if_pos h0).trans ?_
  show applyF (col.obj μ).obj (blacksAfter t 0) (col.vec μ) = _
  rw [h1]
  rfl

/-- Example. On one upward strand `μ` the ground field in the block without black strands and zero
in the others has the class of the highest weight vector. -/
theorem isClass_highest (hD : (D : ℤ) = C.index) (μ : I → ℕ) :
    IsClass (r := ![(μ, true)]) Q D col
      (fun ν => (scaledQuasiIso C Q D (labels C w ![(μ, true)]) ν).Q.obj
        (WebsterDerivedSanity.unitFamily C Q D 0 ν))
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] col.vec μ : Completion col ![(μ, true)]) := by
  classical
  have hu := StendhalTriple.subsingleton_zero (lam := labels C w ![(μ, true)])
  let t₀ : StendhalTriple (labels C w ![(μ, true)]) (0 : Multiset I) :=
    ⟨seqOfList [] rfl, ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ _ _ => le_rfl⟩⟩
  let a : ∀ ν : Multiset I, StendhalTriple (labels C w ![(μ, true)]) ν → QSeries :=
    fun ν _ => if ν = 0 then 1 else 0
  refine (FloerLinks.Webster.isClass_iff_of_eq_index hD).2 ⟨a, (Set.finite_singleton 0).subset
    fun ν ⟨t, ht⟩ => by_contra fun h => ht (if_neg h), fun ν s j => ?_, ?_⟩
  · by_cases hν : ν = 0
    · subst hν
      rw [finsum_eq_single _ s fun t h => absurd (Subsingleton.elim t s) h, gram_zero, mul_one]
      show QSeries.coeff (if (0 : Multiset I) = 0 then (1 : QSeries) else 0) j = _
      rw [if_pos rfl]
      show HahnSeries.coeff (1 : LaurentSeries ℤ) j = _
      have hf : WebsterDerivedSanity.unitFamily C Q D (ls := labels C w ![(μ, true)]) 0 0 =
          WebsterDerivedSanity.single C Q D (regularZero (form C D) (symmetrizer C D) Q _) 0 :=
        dif_pos rfl
      have hz : ∀ i : ℤ, (i ≠ 0 ∨ j ≠ 0) → Module.finrank k ((cohomology C Q D _ s i j).obj
          ((scaledQuasiIso C Q D _ 0).Q.obj (WebsterDerivedSanity.unitFamily C Q D 0 0))) = 0 :=
        fun i h => by
          rw [hf]
          have := ModuleCat.isZero_iff_subsingleton.1
            ((WebsterDerivedSanity.isZero_cohomology_unit_iff C Q D s 0 i j).2 h)
          exact Module.finrank_zero_of_subsingleton
      show _ = eulerCoeff C Q D _ s ((scaledQuasiIso C Q D _ 0).Q.obj
        (WebsterDerivedSanity.unitFamily C Q D 0 0)) j
      rw [eulerCoeff, finsum_eq_single _ 0 fun i hi => by rw [hz i (Or.inl hi)]; simp,
        HahnSeries.coeff_one]
      split_ifs with hj
      · subst hj
        rw [hf, WebsterDerivedSanity.finrank_cohomology_unit C Q D s 0]
        simp
      · rw [hz 0 (Or.inr hj)]
        simp
    · have hf : WebsterDerivedSanity.unitFamily C Q D (ls := labels C w ![(μ, true)]) 0 ν =
          WebsterDerivedSanity.single C Q D (GradedModuleCatB.fdZero k _) 0 := dif_neg hν
      rw [finsum_eq_zero_of_forall_eq_zero fun t => by simp only [a, if_neg hν, zero_mul],
        eulerCoeff, finsum_eq_zero_of_forall_eq_zero fun i => ?_]
      · exact HahnSeries.coeff_zero
      · rw [hf]
        have := ModuleCat.isZero_iff_subsingleton.1
          ((WebsterDerivedSanity.isZero_cohomology_single_iff C Q D
            (GradedModuleCatB.fdZero k _) s 0 i j).2 fun ⟨_, x, _, _, hx⟩ => hx (PUnit.ext x 0))
        rw [Module.finrank_zero_of_subsingleton]
        simp
  · rw [finsum_eq_single _ 0 fun ν hν => finsum_eq_zero_of_forall_eq_zero fun t => by
        simp only [a, if_neg hν]; exact TensorProduct.zero_tmul _ _,
      finsum_eq_single _ t₀ fun t ht => absurd (Subsingleton.elim t t₀) ht, projectiveVector_none]
    simp only [a, if_pos]
    rfl

/-- With two black strands on the right of a red one the left one acts first. -/
theorem projectiveVector_two (μ : I → ℕ) (i i' : I)
    (t : StendhalTriple (labels C w ![(μ, true)]) ({i, i'} : Multiset I))
    (ht : (t.kappa 0 : ℕ) = 0) (hs : List.ofFn t.seq.1 = [i, i']) :
    projectiveVector col ![(μ, true)] t =
      (col.obj μ).obj.ρ (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum
          ℤ[T;T⁻¹] S.q i' 1)
        ((col.obj μ).obj.ρ (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum
          ℤ[T;T⁻¹] S.q i 1) (col.vec μ)) := by
  have h0 : kappaOrCard t 0 = 0 := (dif_pos Nat.one_pos).trans ht
  have h1 : blacksAfter t 0 = [i, i'] := by
    rw [blacksAfter, h0, kappaOrCard, dif_neg (by omega), hs]
    rfl
  unfold projectiveVector
  refine (if_pos h0).trans ?_
  show applyF (col.obj μ).obj (blacksAfter t 0) (col.vec μ) = _
  rw [h1]
  rfl

/-- A black strand on the left of all red strands gives `0`. -/
theorem projectiveVector_left {n : ℕ} (r : Fin (n + 1) → (I → ℕ) × Bool) {ν : Multiset I}
    (t : StendhalTriple (labels C w r) ν) (ht : (t.kappa 0 : ℕ) ≠ 0) :
    projectiveVector col r t = 0 := by
  have h0 : kappaOrCard t 0 = (t.kappa 0 : ℕ) := dif_pos (Nat.succ_pos n)
  unfold projectiveVector
  exact if_neg (by rw [h0]; exact ht)

/-- With two red strands and one black strand on the right of both, `F_i` acts on the product,
whose first factor is the right end. -/
theorem projectiveVector_both (μ₀ μ₁ : I → ℕ) (i : I)
    (t : StendhalTriple (labels C w ![(μ₀, true), (μ₁, true)]) ({i} : Multiset I))
    (ht : (t.kappa 1 : ℕ) = 0) :
    projectiveVector col ![(μ₀, true), (μ₁, true)] t =
      applyF (RibbonDiagramB.obj ((FreeMonoidalCategory.of (signed col.obj (μ₁, true))).tensor
        (RibbonDiagramB.listRow [signed col.obj (μ₀, true)]))).obj [i]
        (col.vec μ₁ ⊗ₜ[ℤ[T;T⁻¹]] col.vec μ₀) := by
  have h1 : kappaOrCard t 1 = 0 := (dif_pos Nat.one_lt_two).trans ht
  have h0 : kappaOrCard t 0 = 0 := (dif_pos Nat.two_pos).trans
    (Nat.le_zero.1 ((Fin.le_def.1 (t.kappa.monotone (Fin.zero_le 1))).trans ht.le))
  have h2 : kappaOrCard t 2 = 1 := dif_neg (by omega)
  have hb0 : blacksAfter t 0 = [] := by
    rw [blacksAfter, h0, h1]
    exact List.take_zero
  have hb1 : blacksAfter t 1 = [i] := by
    rw [blacksAfter, h1, h2, ofFn_seq_singleton]
    rfl
  unfold projectiveVector
  refine (if_pos h0).trans ?_
  show applyF (RibbonDiagramB.obj ((FreeMonoidalCategory.of (signed col.obj (μ₁, true))).tensor
    (RibbonDiagramB.listRow [signed col.obj (μ₀, true)]))).obj (blacksAfter t 1) (col.vec μ₁
      ⊗ₜ[ℤ[T;T⁻¹]] applyF (col.obj μ₀).obj (blacksAfter t 0) (col.vec μ₀)) = _
  rw [hb0, hb1]
  rfl

/-- With two red strands and one black strand between them the vector of the right end is the
first factor and `F_i` acts on the left end alone. -/
theorem projectiveVector_middle (μ₀ μ₁ : I → ℕ) (i : I)
    (t : StendhalTriple (labels C w ![(μ₀, true), (μ₁, true)]) ({i} : Multiset I))
    (ht0 : (t.kappa 0 : ℕ) = 0) (ht1 : (t.kappa 1 : ℕ) = 1) :
    projectiveVector col ![(μ₀, true), (μ₁, true)] t =
      col.vec μ₁ ⊗ₜ[ℤ[T;T⁻¹]] (col.obj μ₀).obj.ρ
        (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q i 1)
        (col.vec μ₀) := by
  have h0 : kappaOrCard t 0 = 0 := (dif_pos Nat.two_pos).trans ht0
  have h1 : kappaOrCard t 1 = 1 := (dif_pos Nat.one_lt_two).trans ht1
  have h2 : kappaOrCard t 2 = 1 := dif_neg (by omega)
  have hb0 : blacksAfter t 0 = [i] := by
    rw [blacksAfter, h0, h1, ofFn_seq_singleton]
    rfl
  have hb1 : blacksAfter t 1 = [] := by
    rw [blacksAfter, h1, h2]
    exact List.take_zero
  unfold projectiveVector
  refine (if_pos h0).trans ?_
  show applyF (RibbonDiagramB.obj ((FreeMonoidalCategory.of (signed col.obj (μ₁, true))).tensor
    (RibbonDiagramB.listRow [signed col.obj (μ₀, true)]))).obj (blacksAfter t 1) (col.vec μ₁
      ⊗ₜ[ℤ[T;T⁻¹]] applyF (col.obj μ₀).obj (blacksAfter t 0) (col.vec μ₀)) = _
  rw [hb0, hb1]
  rfl

/-- With three red strands, a black strand after the first and one after the last: the operator of
the first acts on the left end alone, that of the second on the whole product. -/
theorem projectiveVector_three (μ₀ μ₁ μ₂ : I → ℕ) (i i' : I)
    (t : StendhalTriple (labels C w ![(μ₀, true), (μ₁, true), (μ₂, true)]) ({i, i'} : Multiset I))
    (ht0 : (t.kappa 0 : ℕ) = 0) (ht1 : (t.kappa 1 : ℕ) = 1) (ht2 : (t.kappa 2 : ℕ) = 1)
    (hs : List.ofFn t.seq.1 = [i, i']) :
    projectiveVector col ![(μ₀, true), (μ₁, true), (μ₂, true)] t =
      applyF (RibbonDiagramB.obj ((FreeMonoidalCategory.of (signed col.obj (μ₂, true))).tensor
        (RibbonDiagramB.listRow [signed col.obj (μ₁, true), signed col.obj (μ₀, true)]))).obj [i']
        (col.vec μ₂ ⊗ₜ[ℤ[T;T⁻¹]] (col.vec μ₁ ⊗ₜ[ℤ[T;T⁻¹]] (col.obj μ₀).obj.ρ
          (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q i 1)
          (col.vec μ₀))) := by
  have h0 : kappaOrCard t 0 = 0 := (dif_pos (by omega)).trans ht0
  have h1 : kappaOrCard t 1 = 1 := (dif_pos (by omega)).trans ht1
  have h2 : kappaOrCard t 2 = 1 := (dif_pos (by omega)).trans ht2
  have h3 : kappaOrCard t 3 = 2 := dif_neg (by omega)
  have hb0 : blacksAfter t 0 = [i] := by
    rw [blacksAfter, h0, h1, hs]
    rfl
  have hb1 : blacksAfter t 1 = [] := by
    rw [blacksAfter, h1, h2]
    exact List.take_zero
  have hb2 : blacksAfter t 2 = [i'] := by
    rw [blacksAfter, h2, h3, hs]
    rfl
  unfold projectiveVector
  refine (if_pos h0).trans ?_
  show applyF (RibbonDiagramB.obj ((FreeMonoidalCategory.of (signed col.obj (μ₂, true))).tensor
      (RibbonDiagramB.listRow [signed col.obj (μ₁, true), signed col.obj (μ₀, true)]))).obj
      (blacksAfter t 2) (col.vec μ₂ ⊗ₜ[ℤ[T;T⁻¹]]
        (applyF (RibbonDiagramB.obj ((FreeMonoidalCategory.of (signed col.obj (μ₁, true))).tensor
          (RibbonDiagramB.listRow [signed col.obj (μ₀, true)]))).obj (blacksAfter t 1)
          (col.vec μ₁ ⊗ₜ[ℤ[T;T⁻¹]] applyF (col.obj μ₀).obj (blacksAfter t 0) (col.vec μ₀)))) = _
  rw [hb0, hb1, hb2]
  rfl

/-- Property (Lemma 4.37). The vectors of the triples span the completed module. -/
theorem span_projectiveVector {n : ℕ} (r : Fin n → (I → ℕ) × Bool) :
    Submodule.span QSeries (Set.range fun p : Σ ν, StendhalTriple (labels C w r) ν =>
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r p.2 : Completion col r)) = ⊤ :=
  FloerLinks.Webster.span_projectiveVector_eq_top col r

/-- At a downward left end the vector starts from the dual vector: with a black strand between the
two reds it is `v ⊗ F_i φ`, which the cap of the source sends to `1`. -/
theorem projectiveVector_middle_down (μ₀ μ₁ : I → ℕ) (i : I)
    (t : StendhalTriple (labels C w ![(μ₀, false), (μ₁, true)]) ({i} : Multiset I))
    (ht0 : (t.kappa 0 : ℕ) = 0) (ht1 : (t.kappa 1 : ℕ) = 1) :
    projectiveVector col ![(μ₀, false), (μ₁, true)] t =
      col.vec μ₁ ⊗ₜ[ℤ[T;T⁻¹]] (col.obj μ₀).obj.dual.ρ
        (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q i 1)
        (col.dualVec μ₀) := by
  have h0 : kappaOrCard t 0 = 0 := (dif_pos Nat.two_pos).trans ht0
  have h1 : kappaOrCard t 1 = 1 := (dif_pos Nat.one_lt_two).trans ht1
  have h2 : kappaOrCard t 2 = 1 := dif_neg (by omega)
  have hb0 : blacksAfter t 0 = [i] := by
    rw [blacksAfter, h0, h1, ofFn_seq_singleton]
    rfl
  have hb1 : blacksAfter t 1 = [] := by
    rw [blacksAfter, h1, h2]
    exact List.take_zero
  unfold projectiveVector
  refine (if_pos h0).trans ?_
  show applyF (RibbonDiagramB.obj ((FreeMonoidalCategory.of (signed col.obj (μ₁, true))).tensor
    (RibbonDiagramB.listRow [signed col.obj (μ₀, false)]))).obj (blacksAfter t 1) (col.vec μ₁
      ⊗ₜ[ℤ[T;T⁻¹]] applyF (col.obj μ₀).obj.dual (blacksAfter t 0) (col.dualVec μ₀)) = _
  rw [hb0, hb1]
  rfl

/-- A weight space that is not zero outside the orbit makes a colour not minuscule. -/
theorem not_isMinuscule_sl2_two {hC₁ : (CartanDatum.typeA 1).IsFiniteType}
    {hN₁ : (CartanDatum.typeA 1).IsNormalized} {q : ℤ[T;T⁻¹]ˣ}
    (col₁ : Colouring (CartanDatum.typeA 1) hC₁ hN₁ q [0]) :
    ¬col₁.IsMinuscule (fun _ => 2) := by
  intro h
  let G := ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC₁ hN₁
  let X := (col₁.obj fun _ => 2).obj
  let v : X.V := col₁.vec fun _ => 2
  have h2 : X.ρ (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q 0 2) v ≠ 0 := fun h0 => by
    have h1 := col₁.dualVec_lowVector fun _ => 2
    rw [show lowVector [0] X (fun _ => 2) v =
      X.ρ (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q 0 2) v from rfl, h0, map_zero] at h1
    exact zero_ne_one h1
  have h1 : X.ρ (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q 0 1) v ≠ 0 := fun h0 => by
    have hm := congrArg (fun a => X.ρ a v) (RestrictedUq.F_mul_F G.latticeDatum ℤ[T;T⁻¹] q 0 1 1)
    simp only [map_mul, Module.End.mul_apply, h0, map_zero, map_smul, LinearMap.smul_apply] at hm
    have : Module.Free ℤ[T;T⁻¹] X.V := (col₁.obj fun _ => 2).property.2
    rcases smul_eq_zero.1 hm.symm with hq | hq
    · rw [show G.cartan.d 0 = 1 from rfl, pow_one] at hq
      have hev := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) hq
      simp [qBinomial] at hev
      rcases Int.isUnit_iff.1 ((Units.isUnit q).map (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1))
        with he | he <;>
      · have hinv : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
            LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (q : ℤ[T;T⁻¹]) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        rw [he] at hev hinv
        omega
    · exact h2 hq
  have hw : X.ρ (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q 0 1) v ∈ X.weight 0 := by
    have hm := X.F_mem 0 1 _ v (col₁.vec_mem fun _ => 2)
    rwa [one_smul, show ((fun _ => ((2 : ℕ) : ℤ)) - G.root 0 : Fin 1 → ℤ) = 0 from
      funext fun i => by
      fin_cases i; show (2 : ℤ) - (CartanDatum.typeA 1).cartan 0 0 = 0; decide] at hm
  obtain ⟨g, -, hg⟩ := h 0 fun hb => h1 ((Submodule.eq_bot_iff _).1 hb _ hw)
  have := congrFun (g.map_eq_zero_iff.1 hg) 0
  simp at this

end Colours

/-- Example. The data of the ribbon element for `𝔰𝔩₂`: `q = T²`, and the sign on the weight `n`
is `(-1)^n`, where the standard ribbon element has `1`. -/
theorem exists_STData_sl2 (hC : (CartanDatum.typeA 1).IsFiniteType)
    (hN : (CartanDatum.typeA 1).IsNormalized) :
    ∃ S : STData (CartanDatum.typeA 1) hC hN [0],
      (S.q : ℤ[T;T⁻¹]) = LaurentPolynomial.T 2 ∧
        ∀ n : ℕ, S.datum.parity (fun _ => (n : ℤ)) = (n : ZMod 2) := by
  refine ⟨
    { longest := CartanDatum.isLongestWord_singleton _ 0
      q := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2
      datum :=
        { denom := 2
          denom_ne_zero := two_ne_zero
          form := AddMonoidHom.mk' (fun x : Fin 1 → ℤ => AddMonoidHom.mk'
            (fun y : Fin 1 → ℤ => x 0 * y 0) fun a b => mul_add _ _ _)
            fun a b => AddMonoidHom.ext fun y => add_mul _ _ _
          form_symm := fun x y => mul_comm _ _
          form_root := fun x i => ?_
          qRoot := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
          qRoot_zpow := zpow_ofNat _ 2
          parity := (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ => ℤ) 0)
          parity_root := fun i => ?_ }
      denom_eq := ?_
      form_eq := fun x y => ?_
      qRoot_eq := IsUnit.unit_spec _
      parity_eq := fun μ => ?_ }, ?_, fun n => ?_⟩
  · fin_cases i
    show x 0 * (CartanDatum.typeA 1).cartan 0 0 = 2 * (((CartanDatum.typeA 1).d 0 : ℤ) * x 0)
    rw [show (CartanDatum.typeA 1).cartan 0 0 = 2 by decide,
      show ((CartanDatum.typeA 1).d 0 : ℤ) = 1 by decide]
    ring
  · fin_cases i
    show ((CartanDatum.typeA 1).cartan 0 0 : ZMod 2) = 0
    rw [show (CartanDatum.typeA 1).cartan 0 0 = 2 by decide]
    decide
  · exact Verlinde.TypeA1.index_eq.symm
  · exact (Verlinde.TypeA1.scaledWeightForm_eq x y).symm
  · simp [twoRhoCheck, extremalSequence]
  · simp [pow_two, ← LaurentPolynomial.T_add]
  · simp

/-- Non-example. No data of the ribbon element of Snyder and Tingley for `𝔰𝔩₂` have the sign `1` on
the weight `1`, as the standard ribbon element has. -/
theorem parity_sl2_ne_zero {hC : (CartanDatum.typeA 1).IsFiniteType}
    {hN : (CartanDatum.typeA 1).IsNormalized} (S : STData (CartanDatum.typeA 1) hC hN [0]) :
    S.datum.parity (fun _ => 1) ≠ 0 := by
  have h := S.parity_eq fun _ => 1
  simp only [twoRhoCheck, extremalSequence] at h
  exact fun h0 => absurd (h0.symm.trans h) (by simp)

/-- Value. In type `B₂` the sign on the highest weight of the spin representation is `-1`: it is
read off `2ρ^∨`, whose value there is `3`, and not off `2ρ`, whose value is `4`. -/
theorem parity_typeB2 {hC : CartanDatum.typeB2.IsFiniteType} {hN : CartanDatum.typeB2.IsNormalized}
    (S : STData CartanDatum.typeB2 hC hN [0, 1, 0, 1]) : S.datum.parity ![1, 0] = 1 ∧
      KLR.CupCap.twoRho CartanDatum.typeB2 [0, 1, 0, 1] ![1, 0] = 4 := by
  refine ⟨?_, by decide⟩
  have h := S.parity_eq ![1, 0]
  rw [show twoRhoCheck CartanDatum.typeB2 [0, 1, 0, 1] ![1, 0] = 3 by decide,
    show ((3 : ℕ) : ZMod 2) = 1 by decide] at h
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Property. For every normalised datum of finite type and every reduced word of the longest
element there is exactly one choice of the data of the ribbon element of Snyder and Tingley. -/
theorem nonempty_unique_STData {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (hN : C.IsNormalized) {w : List I} (hw : C.IsLongestWord w) :
    Nonempty (Unique (STData C hC hN w)) := by
  obtain ⟨S⟩ := FloerLinks.Webster.nonempty_stData C hC hN hw
  refine ⟨⟨⟨S⟩, fun S' => ?_⟩⟩
  have hroot : ∀ S : STData C hC hN w, S.datum.qRoot = (LaurentPolynomial.isUnit_T 1).unit :=
    fun S => Units.ext S.qRoot_eq
  have hq : S.q = S'.q := by
    rw [← S.datum.qRoot_zpow, ← S'.datum.qRoot_zpow, hroot, hroot, S.denom_eq, S'.denom_eq]
  have hform : S.datum.form = S'.datum.form :=
    AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => (S.form_eq x y).trans (S'.form_eq x y).symm
  have hpar : S.datum.parity = S'.datum.parity := AddMonoidHom.ext fun x => by
    have hx : x = (fun i => ((x i).toNat : ℤ)) - fun i => ((-x i).toNat : ℤ) := by
      funext i
      simp only [Pi.sub_apply]
      omega
    rw [hx, map_sub, map_sub, S.parity_eq, S.parity_eq, S'.parity_eq, S'.parity_eq]
  have hden := S.denom_eq.trans S'.denom_eq.symm
  have hr := (hroot S).trans (hroot S').symm
  obtain ⟨q, ⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _⟩ := S
  obtain ⟨q', ⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _⟩ := S'
  dsimp only at hq hform hpar hden hr
  subst hq hform hpar hden hr
  rfl

/-- Non-example. There are no data of the ribbon element of Snyder and Tingley along the empty
word, along which the sign would be that of the standard ribbon element. -/
theorem isEmpty_STData_nil {hC : (CartanDatum.typeA 1).IsFiniteType}
    {hN : (CartanDatum.typeA 1).IsNormalized} :
    IsEmpty (STData (CartanDatum.typeA 1) hC hN []) :=
  ⟨fun S => CartanDatum.not_isLongestWord_nil _ S.longest⟩

/-- Non-example. There is no colouring along the empty word: the dual vector would be `1` on the
highest weight vector, which has not the lowest weight. -/
theorem isEmpty_colouring_nil {hC : (CartanDatum.typeA 1).IsFiniteType}
    {hN : (CartanDatum.typeA 1).IsNormalized} (q : ℤ[T;T⁻¹]ˣ) :
    IsEmpty (Colouring (CartanDatum.typeA 1) hC hN q []) :=
  ⟨fun col => one_ne_zero ((col.dualVec_lowVector fun _ => 1).symm.trans
    (col.dualVec_eq_zero (fun _ => 1) _ (fun e => by simpa [dualWeight] using congrFun e 0) _
      (col.vec_mem fun _ => 1)))⟩

section Circle

open CategoryTheory MonoidalCategory KLR KLR.CupCap QuantumGroup Webster

open scoped LaurentPolynomial TensorProduct

variable {hC : (CartanDatum.typeA 1).IsFiniteType} {hN : (CartanDatum.typeA 1).IsNormalized}

/-- The Weyl modules as a choice of the modules of the colours. -/
def sl2Colouring (q : ℤ[T;T⁻¹]ˣ) : Colouring (CartanDatum.typeA 1) hC hN q [0] where
  obj := sl2WeylModule hC hN q
  vec := sl2WeylVec hC hN q
  vec_ne_zero := sl2WeylVec_ne_zero hC hN q
  vec_mem := sl2WeylVec_mem hC hN q
  E_vec := sl2Weyl_E_vec hC hN q
  generated := sl2WeylVec_generated hC hN q
  dualVec := sl2WeylDual hC hN q
  dualVec_lowVector := sl2WeylDual_F_vec hC hN q
  dualVec_eq_zero := sl2WeylDual_eq_zero hC hN q

/-- An inverse undoes. -/
theorem inv_apply_of_hom_apply {q : ℤ[T;T⁻¹]ˣ}
    {X Y : FreeLusztigRep (ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN) ℤ[T;T⁻¹] q}
    (e : X ≅ Y) {z : X.obj.V} {w : Y.obj.V} (h : e.hom.hom.1 z = w) : e.inv.hom.1 w = z := by
  rw [← h]
  exact congrArg (fun f : X ⟶ X => f.hom.1 z) e.hom_inv_id

/-- The inverse twist of the vector representation is `-T⁻³`. -/
theorem twist_inv_vector (S : STData (CartanDatum.typeA 1) hC hN [0]) :
    let : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected _ hC hN) ℤ[T;T⁻¹] S.q) :=
      (S.datum.laurentRibbon S.qRoot_eq).braided
    ∀ v : ((sl2Colouring S.q).obj fun _ : Fin 1 => 1).obj.V,
      (((S.datum.laurentRibbon S.qRoot_eq).twist).inv.app
        ((sl2Colouring S.q).obj fun _ : Fin 1 => 1)).hom.1 v =
          (-LaurentPolynomial.T (-3) : ℤ[T;T⁻¹]) • v := by
  intro _ v
  let L := S.datum.laurentRibbon S.qRoot_eq
  let X := (sl2Colouring (hC := hC) (hN := hN) S.q).obj fun _ : Fin 1 => 1
  have h : (L.twist.hom.app X).hom.1 v = (-LaurentPolynomial.T 3 : ℤ[T;T⁻¹]) • v := by
    refine (twist_colour (sl2Colouring S.q) (fun _ => 1) v).trans (congrArg (· • v) ?_)
    have h1 : twoRhoCheck (CartanDatum.typeA 1) [0] (fun _ => 1) = 1 := by decide
    have h2 : KLR.CupCap.twoRho (CartanDatum.typeA 1) [0] (fun _ => 1) = 1 := by decide
    rw [h1, h2, Verlinde.TypeA1.scaledWeightForm_eq, Verlinde.TypeA1.index_eq]
    norm_num
  have h1 : (L.twist.inv.app X).hom.1 ((L.twist.hom.app X).hom.1 v) = v :=
    congrArg (fun f : X ⟶ X => f.hom.1 v) (L.twist.hom_inv_id_app X)
  rw [h, map_smul] at h1
  refine Eq.trans ?_ (congrArg ((-LaurentPolynomial.T (-3) : ℤ[T;T⁻¹]) • ·) h1)
  beta_reduce
  rw [smul_smul, neg_mul_neg, ← LaurentPolynomial.T_add]
  norm_num
  rfl

/-- An element that the braiding sends to the coevaluation, with its value `T + T⁵`. -/
theorem exists_braiding_eq_coevaluation (S : STData (CartanDatum.typeA 1) hC hN [0]) :
    let : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected _ hC hN) ℤ[T;T⁻¹] S.q) :=
      (S.datum.laurentRibbon S.qRoot_eq).braided
    let X := (sl2Colouring S.q).obj fun _ : Fin 1 => 1
    ∃ z : Module.Dual ℤ[T;T⁻¹] X.obj.V ⊗[ℤ[T;T⁻¹]] X.obj.V,
      (β_ (Xᘁ : FreeLusztigRep _ _ _) X).hom.hom.1 z =
          (η_ X (Xᘁ : FreeLusztigRep _ _ _)).hom.1 (1 : ℤ[T;T⁻¹]) ∧
        contractLeft ℤ[T;T⁻¹] X.obj.V z = LaurentPolynomial.T 1 + LaurentPolynomial.T 5 := by
  intro _ _
  let G := ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN
  let L := S.datum.laurentRibbon S.qRoot_eq
  let : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] S.q) := L.braided
  let μ : Fin 1 → ℕ := fun _ => 1
  let col : Colouring (CartanDatum.typeA 1) hC hN S.q [0] := sl2Colouring S.q
  let X : FreeLusztigRep G ℤ[T;T⁻¹] S.q := col.obj μ
  let X' : FreeLusztigRep G ℤ[T;T⁻¹] S.q := Xᘁ
  let e₀ : X.obj.V := (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])
  let e₁ : X.obj.V := (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹])
  let p₀ : Module.Dual ℤ[T;T⁻¹] X.obj.V :=
    (LinearMap.proj 0 : (Fin 2 → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹])
  let p₁ : Module.Dual ℤ[T;T⁻¹] X.obj.V :=
    (LinearMap.proj 1 : (Fin 2 → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹])
  have hroot : G.root 0 = fun _ => (2 : ℤ) := funext fun i => by
    fin_cases i; show (CartanDatum.typeA 1).cartan 0 0 = 2; decide
  have hTq : ∀ n : ℤ,
      ((S.q ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (2 * n) := fun n => by
    rw [← S.datum.qRoot_zpow, ← zpow_mul, qRoot_zpow_eq, S.denom_eq, Verlinde.TypeA1.index_eq]
  have he₀ : e₀ ∈ X.obj.weight fun _ => 1 := col.vec_mem μ
  have he₁ : e₁ ∈ X.obj.weight fun _ => -1 := by
    have h := X.obj.F_mem 0 1 _ e₀ he₀
    rw [one_smul, hroot] at h
    rw [show e₁ = X.obj.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) e₀ from
      (sl2Weyl_F_vec hC hN S.q μ 1).symm]
    exact h
  have hX : ∀ v : Fin 2 → ℤ[T;T⁻¹],
      v = v 0 • (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) + v 1 • Pi.single 1 1 := fun v => by
    funext a
    fin_cases a <;> simp
  have hp₁ : p₁ ∈ X.obj.dual.weight fun _ => 1 := fun y hy v hv => by
    refine (hv : v ∈ G.weylDegree _ _ _ y) 1 fun h => hy (h.symm.trans ?_)
    show (fun i => (μ i : ℤ)) - (1 : ℕ) • G.root default = _
    rw [one_smul, show G.root default = fun _ => (2 : ℤ) from hroot]
    funext a
    show (1 : ℤ) - 2 = -1
    norm_num
  have hEp₁ : ∀ (i : Fin 1) (n : ℕ), n ≠ 0 →
      X.obj.dual.ρ (RestrictedUq.E G.latticeDatum _ S.q i n) p₁ = 0 := fun i n hn => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    refine LinearMap.ext fun (v : X.obj.V) => ?_
    have hw := X.obj.dual.E_mem 0 n _ p₁ hp₁
    rw [hroot] at hw
    have hy : ∀ y : Fin 1 → ℤ, y = (fun _ => 1) ∨ y = (fun _ => -1) →
        y ≠ -((fun _ => 1) + n • fun _ => (2 : ℤ)) := fun y h e => by
      have e0 := congrFun e 0
      simp at e0
      rcases h with rfl | rfl <;> simp at e0 <;> omega
    let φ : Module.Dual ℤ[T;T⁻¹] X.obj.V :=
      X.obj.dual.ρ (RestrictedUq.E G.latticeDatum _ S.q 0 n) p₁
    show φ v = 0
    rw [show v = (v : Fin 2 → ℤ[T;T⁻¹]) 0 • e₀ + (v : Fin 2 → ℤ[T;T⁻¹]) 1 • e₁ from hX v, map_add,
      map_smul, map_smul, show φ e₀ = 0 from hw _ (hy _ (Or.inl rfl)) e₀ he₀,
      show φ e₁ = 0 from hw _ (hy _ (Or.inr rfl)) e₁ he₁]
    simp
  have hFp₁ : X.obj.dual.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) p₁ =
      -(LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) • p₀ := by
    refine LinearMap.ext fun v => ?_
    show RestrictedUq.contragredient X.obj.ρ _ p₁ v = _
    rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_F, MulOpposite.unop_op]
    simp
    have hF1 : X.obj.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) e₁ = 0 :=
      LusztigRep.weyl_F_single_eq_zero _ _ S.q _ _ rfl 0 1 1 (Nat.lt_succ_self 1)
    have hF0 : X.obj.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) e₀ = e₁ :=
      sl2Weyl_F_vec hC hN S.q μ 1
    have hK : X.obj.ρ (RestrictedUq.K G.latticeDatum _ S.q (G.cartan.d 0 • G.coroot 0)) e₁ =
        (LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) • e₁ :=
      (X.obj.K_apply _ _ e₁ he₁).trans (congrArg (· • e₁) ((hTq _).trans rfl))
    have hv : (v : X.obj.V) = (v : Fin 2 → ℤ[T;T⁻¹]) 0 • e₀ + (v : Fin 2 → ℤ[T;T⁻¹]) 1 • e₁ :=
      hX v
    have hFv : X.obj.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) v =
        (v : Fin 2 → ℤ[T;T⁻¹]) 0 • e₁ := by
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, hF0, hF1, smul_zero, add_zero]
    rw [hFv, map_smul, hK, map_smul, map_smul]
    show (v : Fin 2 → ℤ[T;T⁻¹]) 0 * (LaurentPolynomial.T (-2) *
      (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) 1) = (v : Fin 2 → ℤ[T;T⁻¹]) 0 * LaurentPolynomial.T (-2)
    simp
  let F (Y : LusztigRep G ℤ[T;T⁻¹] S.q) : Y.V →ₗ[ℤ[T;T⁻¹]] Y.V :=
    Y.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1)
  have hF0 : F X.obj e₀ = e₁ := sl2Weyl_F_vec hC hN S.q μ 1
  let B : Module.Dual ℤ[T;T⁻¹] X.obj.V ⊗[ℤ[T;T⁻¹]] X.obj.V →ₗ[ℤ[T;T⁻¹]]
      X.obj.V ⊗[ℤ[T;T⁻¹]] Module.Dual ℤ[T;T⁻¹] X.obj.V := (β_ X' X).hom.hom.1
  have hB : ∀ (y : Fin 1 → ℤ) (v : X.obj.V), v ∈ X.obj.weight y →
      B (p₁ ⊗ₜ[ℤ[T;T⁻¹]] v) = (LaurentPolynomial.T (y 0) : ℤ[T;T⁻¹]) • v ⊗ₜ[ℤ[T;T⁻¹]] p₁ :=
    fun y v hv => by
    refine ((S.datum.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent
      S.qRoot_eq).exists.choose_spec.1 X' X _ y p₁ v hp₁ hv hEp₁).trans ?_
    refine congrArg (· • (v ⊗ₜ[ℤ[T;T⁻¹]] p₁)) ?_
    show ((S.datum.qRoot ^ S.datum.form _ y : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = _
    rw [qRoot_zpow_eq, S.form_eq, Verlinde.TypeA1.scaledWeightForm_eq, one_mul]
  have hB₀ := hB _ e₀ he₀
  have hB₁ := hB _ e₁ he₁
  let u : Module.Dual ℤ[T;T⁻¹] X.obj.V ⊗[ℤ[T;T⁻¹]] X.obj.V :=
    (X'.obj ⊗ X.obj).ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) (p₁ ⊗ₜ[ℤ[T;T⁻¹]] e₀)
  have hu : u = (LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) • (p₁ ⊗ₜ[ℤ[T;T⁻¹]] e₁) +
      -(LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) • (p₀ ⊗ₜ[ℤ[T;T⁻¹]] e₀) := by
    refine (LusztigRep.tensor_F_one_apply_tmul X.obj.dual X.obj 0 p₁ e₀).trans ?_
    rw [X.obj.dual.K_apply _ _ p₁ hp₁,
      show X.obj.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) e₀ = e₁ from hF0, hFp₁, hTq,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rfl
  have hBu : B u = -(LaurentPolynomial.T (-3) : ℤ[T;T⁻¹]) • (e₀ ⊗ₜ[ℤ[T;T⁻¹]] p₀) +
      (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • (e₁ ⊗ₜ[ℤ[T;T⁻¹]] p₁) := by
    refine (LinearMap.congr_fun ((β_ X' X).hom.hom.2.1
      (RestrictedUq.F G.latticeDatum _ S.q 0 1)) _).trans ?_
    show (X.obj ⊗ X.obj.dual).ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) (B (p₁ ⊗ₜ e₀)) = _
    refine (congrArg _ hB₀).trans ((map_smul _ _ _).trans ?_)
    refine (congrArg ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • ·)
      (LusztigRep.tensor_F_one_apply_tmul X.obj X.obj.dual 0 e₀ p₁)).trans ?_
    rw [X.obj.K_apply _ _ e₀ he₀, show X.obj.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) e₀ = e₁
      from hF0, hFp₁, hTq]
    show (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) •
      (((LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) • e₀) ⊗ₜ[ℤ[T;T⁻¹]]
        (-(LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) • p₀) + e₁ ⊗ₜ[ℤ[T;T⁻¹]] p₁) = _
    rw [smul_add, TensorProduct.smul_tmul_smul, smul_smul, mul_neg, mul_neg,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    rfl
  let z : Module.Dual ℤ[T;T⁻¹] X.obj.V ⊗[ℤ[T;T⁻¹]] X.obj.V :=
    (LaurentPolynomial.T 1 + LaurentPolynomial.T 5 : ℤ[T;T⁻¹]) • (p₁ ⊗ₜ[ℤ[T;T⁻¹]] e₁) +
      -(LaurentPolynomial.T 3 : ℤ[T;T⁻¹]) • u
  have hη : (η_ X X').hom.1 (1 : ℤ[T;T⁻¹]) =
      (e₀ ⊗ₜ[ℤ[T;T⁻¹]] p₀ + e₁ ⊗ₜ[ℤ[T;T⁻¹]] p₁ :
        X.obj.V ⊗[ℤ[T;T⁻¹]] Module.Dual ℤ[T;T⁻¹] X.obj.V) := by
    have : Module.Finite ℤ[T;T⁻¹] X.obj.V := X.property.1
    have : Module.Free ℤ[T;T⁻¹] X.obj.V := X.property.2
    refine (Module.projectiveCoevaluation_apply_one ℤ[T;T⁻¹] X.obj.V).trans
      (Module.dualTensorHom_comm_injective ℤ[T;T⁻¹] X.obj.V ?_)
    refine (Module.dualTensorHom_comm_projectiveCoevaluationElement ℤ[T;T⁻¹] X.obj.V).trans
      (LinearMap.ext fun v => ?_)
    simp only [map_add, TensorProduct.comm_tmul, LinearMap.add_apply, dualTensorHom_apply,
      LinearMap.id_apply]
    exact hX v
  have hBz : B z = (η_ X X').hom.1 (1 : ℤ[T;T⁻¹]) := by
    have key : ∀ {M : Type} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (a b : M),
        (LaurentPolynomial.T 1 + LaurentPolynomial.T 5 : ℤ[T;T⁻¹]) •
            (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • b +
          -(LaurentPolynomial.T 3 : ℤ[T;T⁻¹]) • (-(LaurentPolynomial.T (-3) : ℤ[T;T⁻¹]) • a +
            (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • b) = a + b := fun a b => by
      simp only [smul_add, smul_smul, add_mul, neg_mul, mul_neg, neg_neg,
        ← LaurentPolynomial.T_add]
      norm_num [add_smul]
      abel
    exact (map_add B _ _).trans ((congrArg₂ (· + ·) ((map_smul B _ _).trans (congrArg _ hB₁))
      ((map_smul B _ _).trans (congrArg _ hBu))).trans ((key _ _).trans hη.symm))
  have hε : contractLeft ℤ[T;T⁻¹] X.obj.V z = LaurentPolynomial.T 1 + LaurentPolynomial.T 5 := by
    simp only [z, hu, map_add, map_smul, contractLeft_apply]
    rw [show p₁ e₁ = 1 from Pi.single_eq_same (M := fun _ : Fin 2 => ℤ[T;T⁻¹]) 1 1,
      show p₀ e₀ = 1 from Pi.single_eq_same (M := fun _ : Fin 2 => ℤ[T;T⁻¹]) 0 1]
    simp
  exact ⟨z, hBz, hε⟩

/-- Value (p. 85). For `SL₂` the circle of the colour `m` has the invariant `(-1)^m [m + 1]`, where
`q` is the square of the variable. -/
theorem linkInvariant_circle_sl2 {S : STData (CartanDatum.typeA 1) hC hN [0]}
    (col : Colouring (CartanDatum.typeA 1) hC hN S.q [0]) (m : ℕ) :
    linkInvariant col (.cup ![((fun _ => m), true), ((fun _ => m), false)] 0 rfl
      (.cap ![((fun _ => m), true), ((fun _ => m), false)] 0 rfl (.nil _))) =
      algebraMap ℤ[T;T⁻¹] QSeries ((-1) ^ m *
        ∑ a ∈ Finset.range (m + 1), LaurentPolynomial.T (2 * ((m : ℤ) - 2 * a))) :=
  FurtherTheory.Webster.linkInvariant_circle_sl2 col m

/-- Value. The circle of the vector representation has the invariant `-(q + q⁻¹)`: with the standard
ribbon element it would be `q + q⁻¹`. -/
theorem linkInvariant_circle_sl2_one {S : STData (CartanDatum.typeA 1) hC hN [0]}
    (col : Colouring (CartanDatum.typeA 1) hC hN S.q [0]) :
    linkInvariant col (.cup ![((fun _ => 1), true), ((fun _ => 1), false)] 0 rfl
      (.cap ![((fun _ => 1), true), ((fun _ => 1), false)] 0 rfl (.nil _))) =
      algebraMap ℤ[T;T⁻¹] QSeries (-(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2))) := by
  rw [linkInvariant_circle_sl2, pow_one, neg_one_mul, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Property. At a downward end the highest weight vector has the weight `μ*`. -/
theorem signedVec_false_mem {q' : ℤ[T;T⁻¹]ˣ}
    (col' : Colouring (CartanDatum.typeA 1) hC hN q' [0]) (μ : Fin 1 → ℕ) :
    (show Module.Dual ℤ[T;T⁻¹] (col'.obj μ).obj.V from col'.signedVec (μ, false)) ∈
      (col'.obj μ).obj.dual.weight fun i => (dualWeight (CartanDatum.typeA 1) [0] μ i : ℤ) :=
  fun y hy v hv => col'.dualVec_eq_zero μ y (fun e => hy (e.trans rfl)) v hv

/-- The vector at a downward end takes the value `1` on the extremal vector of the lowest weight. -/
theorem signedVec_false_lowVector {q' : ℤ[T;T⁻¹]ˣ}
    (col' : Colouring (CartanDatum.typeA 1) hC hN q' [0]) (μ : Fin 1 → ℕ) :
    (show Module.Dual ℤ[T;T⁻¹] (col'.obj μ).obj.V from col'.signedVec (μ, false))
      (lowVector [0] (col'.obj μ).obj μ (col'.vec μ)) = 1 :=
  col'.dualVec_lowVector μ

/-- Value. For `𝔰𝔩₂` and weight `1` the dual vector is `1` on `F v`. -/
theorem dualVec_F_vec {q' : ℤ[T;T⁻¹]ˣ} (col' : Colouring (CartanDatum.typeA 1) hC hN q' [0]) :
    col'.dualVec (fun _ => 1) ((col'.obj fun _ => 1).obj.ρ (RestrictedUq.F
      (ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN).latticeDatum ℤ[T;T⁻¹] q' 0 1)
        (col'.vec fun _ => 1)) = 1 :=
  col'.dualVec_lowVector fun _ => 1

/-- Value (p. 71). For `𝔰𝔩₃`, the word `0 1 0` and the weight `(a, b)` the dual vector is `1` on
`F₀^(b) F₁^(a + b) F₀^(a) v`. -/
theorem dualVec_sl3 {hC : (CartanDatum.typeA 2).IsFiniteType}
    {hN : (CartanDatum.typeA 2).IsNormalized} {q : ℤ[T;T⁻¹]ˣ}
    (col : Colouring (CartanDatum.typeA 2) hC hN q [0, 1, 0]) (μ : Fin 2 → ℕ) :
    let F := fun i m => (col.obj μ).obj.ρ (RestrictedUq.F
      (ReductiveDatum.simplyConnected (CartanDatum.typeA 2) hC hN).latticeDatum ℤ[T;T⁻¹] q i m)
    col.dualVec μ (F 0 (μ 1) (F 1 (μ 0 + μ 1) (F 0 (μ 0) (col.vec μ)))) = 1 := by
  intro F
  have h := col.dualVec_lowVector μ
  have he : extremalSequence (CartanDatum.typeA 2) [0, 1, 0] (fun i => (μ i : ℤ)) =
      [(0, μ 0), (1, μ 0 + μ 1), (0, μ 1)] := by
    have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
    have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
    have h00 : (CartanDatum.typeA 2).cartan 0 0 = 2 := by decide
    simp [extremalSequence, CartanDatum.simpleReflection, CartanDatum.simpleRoot, h01, h10, h00]
    omega
  rw [lowVector, he] at h
  exact h

/-- Non-example. No colouring has, for the weight `1`, a vector of the lowest weight. -/
theorem vec_notMem_lowest {q' : ℤ[T;T⁻¹]ˣ} (col' : Colouring (CartanDatum.typeA 1) hC hN q' [0]) :
    col'.vec (fun _ => 1) ∉ (col'.obj fun _ => 1).obj.weight fun _ => -1 := fun h =>
  col'.vec_ne_zero _ (Submodule.disjoint_def.1
    ((col'.obj fun _ => 1).obj.iSupIndep_weight.pairwiseDisjoint
      (by intro e; simpa using congrFun e 0)) _ (col'.vec_mem fun _ => 1) h)

/-- Value. For any choice of the modules of the colours of `𝔰𝔩₂` the cap of the vector
representation sends `φ ⊗ F v` to `1`, as the source normalises it. -/
theorem rtHom_cap_dualVec {S : STData (CartanDatum.typeA 1) hC hN [0]}
    (col : Colouring (CartanDatum.typeA 1) hC hN S.q [0]) :
    rtHom col (.cap ![((fun _ => 1), true), ((fun _ => 1), false)] 0 rfl (.nil _))
        (col.dualVec (fun _ => 1) ⊗ₜ[ℤ[T;T⁻¹]] (col.obj fun _ => 1).obj.ρ (RestrictedUq.F
          (ReductiveDatum.simplyConnected _ hC hN).latticeDatum ℤ[T;T⁻¹] S.q 0 1)
            (col.vec fun _ => 1)) = (1 : ℤ[T;T⁻¹]) := by
  let G := ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN
  let L := S.datum.laurentRibbon S.qRoot_eq
  let : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] S.q) := L.braided
  let X : FreeLusztigRep G ℤ[T;T⁻¹] S.q := col.obj fun _ => 1
  let X' : FreeLusztigRep G ℤ[T;T⁻¹] S.q := Xᘁ
  have hmap : rtHom col (.cap ![((fun _ => 1), true), ((fun _ => 1), false)] 0 rfl (.nil _)) =
      (ε_ X X').hom.1 :=
    congrArg (fun f : MonoidalCategoryStruct.tensorObj X' X ⟶ 𝟙_ _ => f.hom.1)
      ((congrArg _ ((Category.comp_id _).trans (slice_eq_place [] [] _ _ _))).trans
        (map_place_capClass (TensorCat.RibbonStructure.mk L.twist L.isRibbon) X))
  exact (LinearMap.congr_fun hmap _).trans (col.dualVec_lowVector fun _ => 1)

/-- Value. Both caps of the vector representation send the vector of the middle black strand
to `1`, as the source normalises them. -/
theorem rtHom_cap_vec (S : STData (CartanDatum.typeA 1) hC hN [0]) :
    let μ : Fin 1 → ℕ := fun _ => 1
    let col := sl2Colouring (hC := hC) (hN := hN) S.q
    rtHom col (.cap ![(μ, true), (μ, false)] 0 rfl (.nil _))
          ((col.dualVec μ : Module.Dual ℤ[T;T⁻¹] (col.obj μ).obj.V) ⊗ₜ[ℤ[T;T⁻¹]]
            actF 0 (col.obj μ).obj (col.vec μ)) = (1 : ℤ[T;T⁻¹]) ∧
      rtHom col (.cap ![(μ, false), (μ, true)] 0 rfl (.nil _))
          (col.vec μ ⊗ₜ[ℤ[T;T⁻¹]] actF 0 (col.obj μ).obj.dual (col.dualVec μ)) =
        (1 : ℤ[T;T⁻¹]) := by
  intro _ _
  let G := ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN
  let L := S.datum.laurentRibbon S.qRoot_eq
  let : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] S.q) := L.braided
  let μ : Fin 1 → ℕ := fun _ => 1
  let col : Colouring (CartanDatum.typeA 1) hC hN S.q [0] := sl2Colouring S.q
  let X : FreeLusztigRep G ℤ[T;T⁻¹] S.q := col.obj μ
  let X' : FreeLusztigRep G ℤ[T;T⁻¹] S.q := Xᘁ
  constructor
  · have hmap : rtHom col (.cap ![(μ, true), (μ, false)] 0 rfl (.nil _)) = (ε_ X X').hom.1 :=
      congrArg (fun f : MonoidalCategoryStruct.tensorObj X' X ⟶ 𝟙_ _ => f.hom.1)
        ((congrArg _ ((Category.comp_id _).trans (slice_eq_place [] [] _ _ _))).trans
          (map_place_capClass (TensorCat.RibbonStructure.mk L.twist L.isRibbon) X))
    refine (LinearMap.congr_fun hmap _).trans ?_
    exact dualVec_F_vec col
  · have hmap : rtHom col (.cap ![(μ, false), (μ, true)] 0 rfl (.nil _)) =
        (L.twist.hom.app X ▷ X' ≫ (β_ X X').hom ≫ ε_ X X').hom.1 :=
      congrArg (fun f : MonoidalCategoryStruct.tensorObj X X' ⟶ 𝟙_ _ => f.hom.1)
        ((congrArg _ ((Category.comp_id _).trans (slice_eq_place [] [] _ _ _))).trans
          (map_place_capClass_false (TensorCat.RibbonStructure.mk L.twist L.isRibbon) X))
    refine (LinearMap.congr_fun hmap _).trans ?_
    let p : Module.Dual ℤ[T;T⁻¹] X.obj.V := col.dualVec μ
    let e₀ : X.obj.V := col.vec μ
    let e₁ : X.obj.V := X.obj.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) e₀
    let Fp : Module.Dual ℤ[T;T⁻¹] X.obj.V :=
      X.obj.dual.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) p
    have hroot : G.root 0 = fun _ => (2 : ℤ) := funext fun i => by
      fin_cases i; show (CartanDatum.typeA 1).cartan 0 0 = 2; decide
    have hTq : ∀ n : ℤ, ((S.q ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (2 * n) :=
      fun n => by
        rw [← S.datum.qRoot_zpow, ← zpow_mul, qRoot_zpow_eq, S.denom_eq, Verlinde.TypeA1.index_eq]
    have he₁ : e₁ ∈ X.obj.weight fun _ => -1 := by
      have h := X.obj.F_mem 0 1 _ e₀ (col.vec_mem μ)
      rw [one_smul, hroot] at h
      exact h
    have hFp : Fp ∈ X.obj.dual.weight fun _ => -1 := by
      have h := X.obj.dual.F_mem 0 1 _ p (signedVec_false_mem col μ)
      rw [one_smul, hroot] at h
      rw [show (fun _ : Fin 1 => (-1 : ℤ)) = (fun i : Fin 1 =>
        (dualWeight (CartanDatum.typeA 1) [0] μ i : ℤ)) - fun _ => 2 from funext (by decide)]
      exact h
    have hK : X.obj.ρ (RestrictedUq.K G.latticeDatum _ S.q (G.cartan.d 0 • G.coroot 0)) e₁ =
        (LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) • e₁ :=
      (X.obj.K_apply _ _ e₁ he₁).trans (congrArg (· • e₁) ((hTq _).trans rfl))
    have hval : Fp e₀ = -LaurentPolynomial.T (-2) := by
      show RestrictedUq.contragredient X.obj.ρ _ p e₀ = _
      rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_F, MulOpposite.unop_op]
      simp
      show p (X.obj.ρ _ e₁) = _
      rw [hK, map_smul, show p e₁ = 1 from dualVec_F_vec col, smul_eq_mul, mul_one]
    have hθ : (L.twist.hom.app X).hom.1 e₀ = (-LaurentPolynomial.T 3 : ℤ[T;T⁻¹]) • e₀ := by
      have h := congrArg (fun f : X ⟶ X => f.hom.1 e₀) (L.twist.inv_hom_id_app X)
      change (L.twist.hom.app X).hom.1 ((L.twist.inv.app X).hom.1 e₀) = e₀ at h
      rw [twist_inv_vector S, map_smul] at h
      conv_rhs => rw [← h, smul_smul, neg_mul_neg, ← LaurentPolynomial.T_add]
      norm_num
    have hβ : (β_ X X').hom.hom.1 (e₀ ⊗ₜ[ℤ[T;T⁻¹]] Fp) =
        (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • (Fp ⊗ₜ[ℤ[T;T⁻¹]] e₀) := by
      refine ((S.datum.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent
        S.qRoot_eq).exists.choose_spec.1 X X' _ _ e₀ Fp (col.vec_mem μ) hFp (col.E_vec μ)).trans ?_
      refine congrArg (· • (Fp ⊗ₜ[ℤ[T;T⁻¹]] e₀)) ?_
      show ((S.datum.qRoot ^ S.datum.form _ _ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = _
      rw [qRoot_zpow_eq, S.form_eq, Verlinde.TypeA1.scaledWeightForm_eq]
      rfl
    show (ε_ X X').hom.1 ((β_ X X').hom.hom.1 ((L.twist.hom.app X).hom.1 e₀ ⊗ₜ[ℤ[T;T⁻¹]] Fp)) = _
    rw [hθ, ← TensorProduct.smul_tmul']
    refine (congrArg (ε_ X X').hom.1 ((map_smul _ _ _).trans (congrArg _ hβ))).trans ?_
    refine ((map_smul _ _ _).trans (congrArg _ (map_smul _ _ _))).trans ?_
    refine (show (-LaurentPolynomial.T 3 : ℤ[T;T⁻¹]) * (LaurentPolynomial.T (-1) * Fp e₀) =
      (1 : ℤ[T;T⁻¹]) from ?_)
    rw [hval, mul_neg, neg_mul_neg, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    norm_num

/-- Value. The cup whose left end runs downward gives the class that Webster's Proposition 7.5
gives the coevaluation of weight one: `-(q + q⁻¹)` times the vector with the black strand between
the red ones plus the vector with it on their right, the class of `L_μ(1)[-1]`. -/
theorem rtHom_cup_sl2 (S : STData (CartanDatum.typeA 1) hC hN [0])
    (t₁ t₀ : StendhalTriple (labels (CartanDatum.typeA 1) [0]
      ![((fun _ : Fin 1 => 1), false), ((fun _ => 1), true)]) ({0} : Multiset (Fin 1)))
    (h₁ : (t₁.kappa 0 : ℕ) = 0 ∧ (t₁.kappa 1 : ℕ) = 1) (h₀ : (t₀.kappa 1 : ℕ) = 0) :
    let r : Fin 2 → (Fin 1 → ℕ) × Bool := ![(fun _ => 1, false), (fun _ => 1, true)]
    let col := sl2Colouring (hC := hC) (hN := hN) S.q
    rtHom col (.cup r 0 rfl (.nil r)) (1 : ℤ[T;T⁻¹]) =
      (-(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) : ℤ[T;T⁻¹]) • projectiveVector col r t₁ +
        projectiveVector col r t₀ := by
  intro r col
  let G := ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN
  let L := S.datum.laurentRibbon S.qRoot_eq
  let : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] S.q) := L.braided
  let μ : Fin 1 → ℕ := fun _ => 1
  let X : FreeLusztigRep G ℤ[T;T⁻¹] S.q := col.obj μ
  let X' : FreeLusztigRep G ℤ[T;T⁻¹] S.q := Xᘁ
  let e₀ : X.obj.V := (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])
  let e₁ : X.obj.V := (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹])
  let p₀ : Module.Dual ℤ[T;T⁻¹] X.obj.V :=
    (LinearMap.proj 0 : (Fin 2 → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹])
  let p₁ : Module.Dual ℤ[T;T⁻¹] X.obj.V :=
    (LinearMap.proj 1 : (Fin 2 → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹])
  let Fp : Module.Dual ℤ[T;T⁻¹] X.obj.V :=
    X.obj.dual.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) p₁
  have hroot : G.root 0 = fun _ => (2 : ℤ) := funext fun i => by
    fin_cases i; show (CartanDatum.typeA 1).cartan 0 0 = 2; decide
  have hTq : ∀ n : ℤ,
      ((S.q ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (2 * n) := fun n => by
    rw [← S.datum.qRoot_zpow, ← zpow_mul, qRoot_zpow_eq, S.denom_eq, Verlinde.TypeA1.index_eq]
  have hF0 : X.obj.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) e₀ = e₁ :=
    sl2Weyl_F_vec hC hN S.q μ 1
  have he₀ : e₀ ∈ X.obj.weight fun _ => 1 := col.vec_mem μ
  have he₁ : e₁ ∈ X.obj.weight fun _ => -1 := by
    have h := X.obj.F_mem 0 1 _ e₀ he₀
    rw [one_smul, hroot, hF0] at h
    exact h
  have hX : ∀ v : Fin 2 → ℤ[T;T⁻¹],
      v = v 0 • (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) + v 1 • Pi.single 1 1 := fun v => by
    funext a
    fin_cases a <;> simp
  have hK : X.obj.ρ (RestrictedUq.K G.latticeDatum _ S.q (G.cartan.d 0 • G.coroot 0)) e₁ =
      (LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) • e₁ :=
    (X.obj.K_apply _ _ e₁ he₁).trans (congrArg (· • e₁) ((hTq _).trans rfl))
  have hFp : (-LaurentPolynomial.T 2 : ℤ[T;T⁻¹]) • Fp = p₀ := by
    refine LinearMap.ext fun v => ?_
    show -LaurentPolynomial.T 2 * RestrictedUq.contragredient X.obj.ρ _ p₁ v = _
    rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_F, MulOpposite.unop_op]
    simp
    have hF1 : X.obj.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) e₁ = 0 :=
      LusztigRep.weyl_F_single_eq_zero _ _ S.q _ _ rfl 0 1 1 (Nat.lt_succ_self 1)
    have hv : (v : X.obj.V) = (v : Fin 2 → ℤ[T;T⁻¹]) 0 • e₀ + (v : Fin 2 → ℤ[T;T⁻¹]) 1 • e₁ :=
      hX v
    have hFv : X.obj.ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) v =
        (v : Fin 2 → ℤ[T;T⁻¹]) 0 • e₁ := by
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, hF0, hF1, smul_zero, add_zero]
    rw [hFv, map_smul, hK, map_smul, map_smul]
    show (v : Fin 2 → ℤ[T;T⁻¹]) 0 * (LaurentPolynomial.T (-2) *
      (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) 1) * LaurentPolynomial.T 2 = (v : Fin 2 → ℤ[T;T⁻¹]) 0
    rw [Pi.single_eq_same (M := fun _ : Fin 2 => ℤ[T;T⁻¹]), mul_one, mul_assoc,
      ← LaurentPolynomial.T_add]
    simp
  have hη : (η_ X X').hom.1 (1 : ℤ[T;T⁻¹]) =
      (e₀ ⊗ₜ[ℤ[T;T⁻¹]] p₀ + e₁ ⊗ₜ[ℤ[T;T⁻¹]] p₁ :
        X.obj.V ⊗[ℤ[T;T⁻¹]] Module.Dual ℤ[T;T⁻¹] X.obj.V) := by
    have : Module.Finite ℤ[T;T⁻¹] X.obj.V := X.property.1
    have : Module.Free ℤ[T;T⁻¹] X.obj.V := X.property.2
    refine (Module.projectiveCoevaluation_apply_one ℤ[T;T⁻¹] X.obj.V).trans
      (Module.dualTensorHom_comm_injective ℤ[T;T⁻¹] X.obj.V ?_)
    refine (Module.dualTensorHom_comm_projectiveCoevaluationElement ℤ[T;T⁻¹] X.obj.V).trans
      (LinearMap.ext fun v => ?_)
    simp only [map_add, TensorProduct.comm_tmul, LinearMap.add_apply, dualTensorHom_apply,
      LinearMap.id_apply]
    exact hX v
  have hv₁ : projectiveVector col r t₁ = e₀ ⊗ₜ[ℤ[T;T⁻¹]] Fp :=
    projectiveVector_middle_down col μ μ 0 t₁ h₁.1 h₁.2
  have hv₀ : projectiveVector col r t₀ =
      (X.obj ⊗ X.obj.dual).ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) (e₀ ⊗ₜ[ℤ[T;T⁻¹]] p₁) := by
    have h1 : kappaOrCard t₀ 1 = 0 := (dif_pos Nat.one_lt_two).trans h₀
    have h0 : kappaOrCard t₀ 0 = 0 := (dif_pos Nat.two_pos).trans
      (Nat.le_zero.1 ((Fin.le_def.1 (t₀.kappa.monotone (Fin.zero_le 1))).trans h₀.le))
    have h2 : kappaOrCard t₀ 2 = 1 := dif_neg (by omega)
    have hb0 : blacksAfter t₀ 0 = [] := by
      rw [blacksAfter, h0, h1]
      exact List.take_zero
    have hb1 : blacksAfter t₀ 1 = [0] := by
      rw [blacksAfter, h1, h2, ofFn_seq_singleton]
      rfl
    unfold projectiveVector
    refine (if_pos h0).trans ?_
    show applyF (RibbonDiagramB.obj ((FreeMonoidalCategory.of (signed col.obj (μ, true))).tensor
      (RibbonDiagramB.listRow [FoamCat.Webster.signed col.obj (μ, false)]))).obj (blacksAfter t₀ 1)
      (col.vec μ ⊗ₜ[ℤ[T;T⁻¹]] applyF (col.obj μ).obj.dual (blacksAfter t₀ 0) (col.dualVec μ)) = _
    rw [hb0, hb1]
    rfl
  have hcup : rtHom col (.cup r 0 rfl (.nil r)) = (η_ X X').hom.1 :=
    congrArg (fun f : 𝟙_ (FreeLusztigRep G ℤ[T;T⁻¹] S.q) ⟶ X ⊗ X' => f.hom.1)
      ((congrArg _ ((Category.comp_id _).trans (slice_eq_place [] [] _ _ _))).trans
        (map_place_cupClass_false (TensorCat.RibbonStructure.mk L.twist L.isRibbon) X))
  have key : ∀ {M : Type} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (a b : M),
      (-LaurentPolynomial.T 2 : ℤ[T;T⁻¹]) • a + b =
        (-(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) : ℤ[T;T⁻¹]) • a +
          (b + (LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) • a) := fun a b => by module
  have hF : (X.obj ⊗ X.obj.dual).ρ (RestrictedUq.F G.latticeDatum _ S.q 0 1) (e₀ ⊗ₜ[ℤ[T;T⁻¹]] p₁) =
      e₁ ⊗ₜ[ℤ[T;T⁻¹]] p₁ + (LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) • (e₀ ⊗ₜ[ℤ[T;T⁻¹]] Fp) := by
    refine (LusztigRep.tensor_F_one_apply_tmul X.obj X.obj.dual 0 e₀ p₁).trans ?_
    rw [X.obj.K_apply _ _ e₀ he₀, hF0, hTq]
    exact (add_comm _ _).trans (congrArg₂ (· + ·) rfl (TensorProduct.smul_tmul' _ _ _).symm)
  refine (LinearMap.congr_fun hcup _).trans (hη.trans ?_)
  rw [← hFp, TensorProduct.tmul_smul]
  refine (key (e₀ ⊗ₜ[ℤ[T;T⁻¹]] Fp) (e₁ ⊗ₜ[ℤ[T;T⁻¹]] p₁)).trans ?_
  exact (congrArg₂ (fun a b : X.obj.V ⊗[ℤ[T;T⁻¹]] Module.Dual ℤ[T;T⁻¹] X.obj.V =>
    (-(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) : ℤ[T;T⁻¹]) • a + b)
    hv₁ (hv₀.trans hF)).symm

/-- Value. A circle with a crossing turned by a curl: its invariant is not symmetric in `q` and
`q⁻¹`. -/
theorem linkInvariant_curl_sl2 (S : STData (CartanDatum.typeA 1) hC hN [0]) :
    linkInvariant (sl2Colouring S.q)
        (.cup (![((fun _ : Fin 1 => 1), false), ((fun _ => 1), true)] ∘
            ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹) 0 rfl
          (.negative ![((fun _ : Fin 1 => 1), false), ((fun _ => 1), true)] 0
            (.cap ![((fun _ : Fin 1 => 1), false), ((fun _ => 1), true)] 0 rfl (.nil _)))) =
      algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T 1 + LaurentPolynomial.T 5) := by
  let G := ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN
  let L := S.datum.laurentRibbon S.qRoot_eq
  let : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] S.q) := L.braided
  let μ : Fin 1 → ℕ := fun _ => 1
  let col : Colouring (CartanDatum.typeA 1) hC hN S.q [0] := sl2Colouring S.q
  let X : FreeLusztigRep G ℤ[T;T⁻¹] S.q := col.obj μ
  let X' : FreeLusztigRep G ℤ[T;T⁻¹] S.q := Xᘁ
  let D : Diagram (![(μ, false), (μ, true)] ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹ ∘ gapSkip 0) _ :=
    .cup (![(μ, false), (μ, true)] ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹) 0 rfl
      (.negative ![(μ, false), (μ, true)] 0 (.cap ![(μ, false), (μ, true)] 0 rfl (.nil _)))
  have hmap : rtHom col D = (η_ X X' ≫ (β_ X' X).inv ≫ X' ◁ L.twist.inv.app X ≫
      (β_ X X').inv ≫ L.twist.hom.app X ▷ X' ≫ (β_ X X').hom ≫ ε_ X X').hom.1 := by
    refine congrArg (fun f : 𝟙_ (FreeLusztigRep G ℤ[T;T⁻¹] S.q) ⟶ 𝟙_ _ => f.hom.1) ?_
    refine ((CategoryTheory.Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      ((congrArg _ (slice_eq_place [] [] _ _ _)).trans (map_place_cupClass _ X))
      ((CategoryTheory.Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((congrArg _ (slice_eq_place [] [] _ _ _)).trans
          (map_place_crossingInv _ (X, true) (X, false)))
        ((congrArg _ ((Category.comp_id _).trans (slice_eq_place [] [] _ _ _))).trans
          (map_place_capClass_false _ X)))))).trans ?_
    rfl
  have hcancel : X' ◁ L.twist.inv.app X ≫ (β_ X X').inv ≫ L.twist.hom.app X ▷ X' ≫
      (β_ X X').hom ≫ ε_ X X' = ε_ X X' := by
    refine (BraidedCategory.braiding_inv_naturality_right_assoc X' (L.twist.inv.app X) _).trans ?_
    refine (congrArg ((β_ X X').inv ≫ ·) ?_).trans ((β_ X X').inv_hom_id_assoc (ε_ X X'))
    refine (MonoidalCategory.comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    refine (congrArg (fun f => f ▷ X' ≫ (β_ X X').hom ≫ ε_ X X')
      (L.twist.inv_hom_id_app X)).trans ?_
    exact (congrArg (· ≫ (β_ X X').hom ≫ ε_ X X') (MonoidalCategory.id_whiskerRight X X')).trans
      (Category.id_comp _)
  obtain ⟨z, hz, hε⟩ := exists_braiding_eq_coevaluation S
  have hval : rtHom col D (1 : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 + LaurentPolynomial.T 5 := by
    rw [hmap, hcancel]
    show (ε_ X X').hom.1 ((β_ X' X).inv.hom.1 ((η_ X X').hom.1 (1 : ℤ[T;T⁻¹]))) = _
    exact (congrArg (ε_ X X').hom.1 (inv_apply_of_hom_apply (β_ X' X) hz)).trans hε
  exact congrArg (algebraMap ℤ[T;T⁻¹] QSeries) hval

end Circle

/-- Example. For `𝔰𝔩₂` the Weyl modules with their first and last coordinates are a choice of the
modules of the colours, in which the weight `1` is minuscule. -/
theorem exists_colouring_sl2 (hC : (CartanDatum.typeA 1).IsFiniteType)
    (hN : (CartanDatum.typeA 1).IsNormalized) (q : ℤ[T;T⁻¹]ˣ) :
    ∃ col : Colouring (CartanDatum.typeA 1) hC hN q [0],
      col.obj = sl2WeylModule hC hN q ∧ col.IsMinuscule fun _ => 1 := by
  refine ⟨sl2Colouring q, rfl, fun x hx => ?_⟩
  have h2 : (CartanDatum.typeA 1).cartan 0 0 = 2 := by decide
  by_cases h1 : x = fun _ => 1
  · exact ⟨1, one_mem _, h1.symm⟩
  · by_cases hm : x = fun _ => -1
    · exact ⟨LinearEquiv.neg ℤ,
        ((CartanDatum.typeA 1).mem_weylGroup_iff_of_unique _).2 (Or.inr rfl), hm.symm⟩
    · refine absurd ((Submodule.eq_bot_iff _).2 fun v (hv : v ∈
        (sl2WeylModule hC hN q fun _ => 1).obj.weight x) => funext fun j => hv j fun hj => ?_) hx
      fin_cases j
      · exact h1 (hj.symm.trans (funext fun a => by simp))
      · refine hm (hj.symm.trans (funext fun a => ?_))
        fin_cases a
        show (1 : ℤ) - (1 • fun i => (CartanDatum.typeA 1).cartan i 0) 0 = -1
        simp [h2]

/-- Value. The minuscule colours of `𝔰𝔩₂` are the weights `0` and `1`. -/
theorem isMinuscule_sl2_iff {hC : (CartanDatum.typeA 1).IsFiniteType}
    {hN : (CartanDatum.typeA 1).IsNormalized} (q : ℤ[T;T⁻¹]ˣ) (μ : Fin 1 → ℕ) :
    (sl2Colouring (hC := hC) (hN := hN) q).IsMinuscule μ ↔ μ 0 ≤ 1 := by
  have h2 : (CartanDatum.typeA 1).cartan 0 0 = 2 := by decide
  constructor
  · intro h
    by_contra hμ
    obtain ⟨g, hg, he⟩ := h _ fun hb => one_ne_zero
      ((Pi.single_eq_same (M := fun _ : Fin (μ 0 + 1) => ℤ[T;T⁻¹]) ⟨1, by omega⟩ 1).symm.trans
        (congrFun ((Submodule.eq_bot_iff _).1 hb _
          ((ReductiveDatum.simplyConnected (CartanDatum.typeA 1) hC hN).single_mem_weylDegree
            ℤ[T;T⁻¹] (fun i => (μ i : ℤ)) (μ 0) ⟨1, by omega⟩ 1)) ⟨1, by omega⟩))
    have h0 : g (fun i => (μ i : ℤ)) 0 = μ 0 - 2 := by
      rw [he]
      show (μ 0 : ℤ) - (1 • fun i => (CartanDatum.typeA 1).cartan i 0) 0 = _
      simp [h2]
    rcases ((CartanDatum.typeA 1).mem_weylGroup_iff_of_unique g).1 hg with rfl | rfl
    · have h1 : (μ 0 : ℤ) = μ 0 - 2 := h0
      omega
    · simp only [LinearEquiv.neg_apply, Pi.neg_apply] at h0
      omega
  · intro hμ x hx
    by_contra hg
    refine hx ((Submodule.eq_bot_iff _).2 fun v (hv : v ∈
      (sl2WeylModule hC hN q μ).obj.weight x) => funext fun j => hv j fun hj => hg ?_)
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact ⟨1, one_mem _, Eq.trans (funext fun i => by simp [h0]) hj⟩
    · refine ⟨LinearEquiv.neg ℤ,
        ((CartanDatum.typeA 1).mem_weylGroup_iff_of_unique _).2 (Or.inr rfl),
        Eq.trans (funext fun i => ?_) hj⟩
      have := j.isLt
      fin_cases i
      show -(μ 0 : ℤ) = (μ 0 : ℤ) - ((j : ℕ) • fun i => (CartanDatum.typeA 1).cartan i 0) 0
      rw [Pi.smul_apply, h2, show (j : ℕ) = 1 by omega, show μ 0 = 1 by omega]
      simp

/-- Example. There are rigid monoidal categories whose objects are the colours of `𝔰𝔩₂`, as the
statement of the categorification asks of the categories it takes colours in. -/
theorem exists_colourCategory : ∃ (V : Type) (_ : Category.{0} V) (_ : MonoidalCategory V)
    (_ : RightRigidCategory V) (obj : (Fin 1 → ℕ) → V), Function.Bijective obj :=
  ⟨DiscreteGroupCat (Multiplicative ℤ), inferInstance, inferInstance, inferInstance,
    fun x => ⟨Multiplicative.ofAdd ((Denumerable.eqv ℤ).symm (x 0))⟩,
    fun x y h => by
      simp only [DiscreteGroupCat.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      funext i; fin_cases i; exact h,
    fun ⟨z⟩ => ⟨fun _ => Denumerable.eqv ℤ z.toAdd, by simp⟩⟩

section Integral

open FloerLinks.Webster (exists_linearEquiv_colouring exists_weightBasis)

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)

/-- Example. For every normalised datum of finite type and every reduced word of the longest
element colourings exist. -/
theorem nonempty_colouring_of_isFiniteType (hC : C.IsFiniteType) (hN : C.IsNormalized)
    (hw : C.IsLongestWord w) (q : ℤ[T;T⁻¹]ˣ) : Nonempty (Colouring C hC hN q w) :=
  FloerLinks.Webster.nonempty_colouring C hC hN hw q

omit col in
/-- Property. The parameter of the data of the ribbon element is no root of unity. -/
theorem STData_q_pow_ne_one (n : ℕ) (hn : n ≠ 0) : S.q ^ n ≠ 1 :=
  S.datum.pow_ne_one_of_qRoot_eq_T S.qRoot_eq n hn

/-- Property. The module of a colour is Lusztig's integral form with `q^(1/D)` adjoined: on a
basis of weight vectors of the integral form, through the highest weight vector and the extremal
vector of the lowest weight, it is the Weyl module, the vector is the highest weight vector and
the form is the coordinate of the extremal vector. -/
theorem exists_linearEquiv_integralForm (μ : I → ℕ) :
    let X := (col.obj μ).obj
    ∃ (N : ℕ) (e : Module.Basis (Fin N) (RatFunc ℚ) (IntegrableModule.RootForm C μ))
      (deg : Fin N → I →₀ ℕ)
      (he : ∀ s, e s ∈ IntegrableModule.RootForm.weightSpace C μ (deg s))
      (hspan : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range e) =
        IntegrableModule.RootForm.integralForm C μ)
      (top low : Fin N) (f : X.V ≃ₗ[ℤ[T;T⁻¹]] (Fin N → ℤ[T;T⁻¹])),
      e top = IntegrableModule.RootForm.vector C μ ∧
      e low = IntegrableModule.RootForm.extremalVector C μ w.reverse ∧
      f (col.vec μ) = Pi.single top 1 ∧
      (∀ a z, f (X.ρ a z) =
        FloerLinks.Webster.weylRep (ReductiveDatum.simplyConnected C hC hN) μ
          (fun i => (μ i : ℤ)) (fun _ => rfl) e deg he hspan ℤ[T;T⁻¹] S.q a (f z)) ∧
      ∀ z, col.dualVec μ z = f z low := by
  obtain ⟨N, e, deg, top, low, he, hspan, htop, hlow⟩ := exists_weightBasis C μ hC S.longest
  obtain ⟨f, hfv, hfρ, -, -, hdual⟩ :=
    exists_linearEquiv_colouring S col μ e deg he hspan htop hlow
  exact ⟨N, e, deg, he, hspan, top, low, f, htop, hlow, hfv, hfρ, hdual⟩

/-- Property. Two colourings differ by exactly one isomorphism of modules that keeps the highest
weight vectors, and it keeps the dual vectors. -/
theorem existsUnique_colouring_equiv (col' : Colouring C hC hN S.q w) (μ : I → ℕ) :
    let X := (col.obj μ).obj
    let X' := (col'.obj μ).obj
    (∃! g : X.V ≃ₗ[ℤ[T;T⁻¹]] X'.V,
      g (col.vec μ) = col'.vec μ ∧ ∀ a z, g (X.ρ a z) = X'.ρ a (g z)) ∧
    ∀ g : X.V ≃ₗ[ℤ[T;T⁻¹]] X'.V, g (col.vec μ) = col'.vec μ →
      (∀ a z, g (X.ρ a z) = X'.ρ a (g z)) → ∀ z, col'.dualVec μ (g z) = col.dualVec μ z :=
  KhovanovStudies.WebsterClasses.existsUnique_colouringEquiv col col' μ

/-- Property. The pairing of the module of `μ*` with that of `μ` is given by the dual vector:
exactly one map to the dual commutes with the action and sends the highest weight vector to it. -/
theorem existsUnique_invariantPairing (μ : I → ℕ) :
    ∃! β : (col.obj (dualWeight C w μ)).obj.V →ₗ[ℤ[T;T⁻¹]]
        Module.Dual ℤ[T;T⁻¹] (col.obj μ).obj.V,
      β (col.vec (dualWeight C w μ)) = col.dualVec μ ∧
      ∀ a u, β ((col.obj (dualWeight C w μ)).obj.ρ a u) = (col.obj μ).obj.dual.ρ a (β u) :=
  KhovanovStudies.WebsterClasses.existsUnique_invariantPairing col μ

/-- Property. Such a pairing is injective. -/
theorem injective_invariantPairing (μ : I → ℕ)
    (β : (col.obj (dualWeight C w μ)).obj.V →ₗ[ℤ[T;T⁻¹]] Module.Dual ℤ[T;T⁻¹] (col.obj μ).obj.V)
    (hv : β (col.vec (dualWeight C w μ)) = col.dualVec μ)
    (hβ : ∀ a u, β ((col.obj (dualWeight C w μ)).obj.ρ a u) =
      (col.obj μ).obj.dual.ρ a (β u)) : Function.Injective β :=
  KhovanovStudies.WebsterClasses.injective_of_invariantPairing col μ β hv hβ

/-- Property. The dual vector is a highest weight vector of the dual module: it has the weight
`μ*` and the divided powers of the `E_i` kill it, so the evaluation pairs `V_(μ*)` with `V_μ`
invariantly, with the value `1` on it and the lowest vector. -/
theorem dualVec_highestWeight (μ : I → ℕ) :
    col.dualVec μ ∈ (col.obj μ).obj.dual.weight (fun j => (dualWeight C w μ j : ℤ)) ∧
      (∀ (i : I) (n : ℕ), n ≠ 0 → (col.obj μ).obj.dual.ρ
        (RestrictedUq.E (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q i n)
        (col.dualVec μ) = 0) ∧
      col.dualVec μ (lowVector w (col.obj μ).obj μ (col.vec μ)) = 1 :=
  ⟨fun y hy => col.dualVec_eq_zero μ y hy,
    fun i n hn => FloerLinks.Webster.contragredient_E_dualVec S col μ i n hn,
    col.dualVec_lowVector μ⟩

/-- Property. A colour `μ` is minuscule exactly when it has only the values `-1`, `0`, `1` on the
coroots, that is, when the weights of its orbit have only these values on the simple coroots. -/
theorem isMinuscule_iff_forall_coroot (μ : I → ℕ) :
    col.IsMinuscule μ ↔
      ∀ g ∈ C.weylGroup, ∀ i, -1 ≤ g (fun j => (μ j : ℤ)) i ∧ g (fun j => (μ j : ℤ)) i ≤ 1 :=
  FurtherNotions.Webster.isMinuscule_iff S col μ

/-- Property. Every reduced word of the longest element gives the same lowest vector, so the
same dual vector. -/
theorem dualVec_lowVector_of_isLongestWord {w' : List I} (hw' : C.IsLongestWord w')
    (μ : I → ℕ) : col.dualVec μ (lowVector w' (col.obj μ).obj μ (col.vec μ)) = 1 := by
  rw [FloerLinks.Webster.lowVector_eq_of_isLongestWord col hw' μ, col.dualVec_lowVector]

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D]
  [Fact (IsParameterPolynomials C Q)] {n : ℕ} (r : Fin n → (I → ℕ) × Bool)

omit [NeZero D] in
/-- Property. Over the empty sequence every object has exactly one class. -/
theorem existsUnique_isClass_empty (hD : (D : ℤ) = C.index) (r₀ : Fin 0 → (I → ℕ) × Bool)
    (X : Cat C Q D (labels C w r₀)) : ∃! x, IsClass Q D col X x := by
  obtain ⟨f, hf⟩ := exists_coeff_eq_eulerCoeff C Q D (emptyTriple (labels C w r₀)) (X 0)
  have h := isClass_empty_iff col Q D r₀ X f
    (by rw [hD]; exact (isSameSeries_self_iff (C.index_ne_zero hC)).2 hf)
  exact ⟨_, (h _).2 rfl, fun x hx => (h x).1 hx⟩

/-- Value. The block of one black strand on the right of a red one, the algebra `k[y]/(y^m)`, has
the graded dimension `∑ q^(-2 d_i a)`, `a < m`. -/
theorem gram_dots_eq_q (ls : Fin 1 → I → ℕ) (i : I) :
    gram C Q C.index.natAbs ls (StendhalTriple.oneRight ls i) (StendhalTriple.oneRight ls i) =
      ∑ a : Fin (ls 0 i), algebraMap ℤ[T;T⁻¹] QSeries
        ((S.q ^ (-(2 * (C.d i : ℤ) * (a : ℕ))) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) :=
  ShortProofs.WebsterClass.gram_oneRight_eq_q S Q ls i

/-- Value (p. 47). The projective module of a triple has the vector of the triple as class. -/
theorem isClass_projective (hD : (D : ℤ) = C.index) {ν : Multiset I}
    (t : StendhalTriple (labels C w r) ν) :
    IsClass Q D col
      (ShortProofs.WebsterClass.moduleObject C Q D (labels C w r)
        (FloerLinks.Webster.projObj C Q D t))
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) :=
  ShortProofs.WebsterClass.isClass_moduleObject_projObj col Q D hD t

open scoped Classical in
/-- Property (p. 33). A complex of `C↑` whose terms are finite direct sums of the projective modules
`T^λ e(t)` with degrees raised by `j` has as class the alternating sum of its terms: the coefficient
of `q^(-j/D)` at the vector of `t` is the number of these summands, with the sign `(-1)^i` in the
cohomological degree `i`. -/
theorem isClass_alternatingSum (hD : (D : ℤ) = C.index)
    (R : FurtherNotions.WebsterClass.TripleComplex C Q D (labels C w r)) :
    IsClass Q D col R.toCat (∑ᶠ ν, ∑ᶠ t : StendhalTriple (labels C w r) ν,
        (R.coefficient t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r)) ∧
      ∀ (ν : Multiset I) (t : StendhalTriple (labels C w r) ν) (j : ℤ),
        QSeries.coeff (R.coefficient t) j = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
          ({x | R.triple ν i x = t ∧ R.deg ν i x = j} : Finset (Fin (R.num ν i))).card :=
  ⟨R.isClass col hD, fun _ _ _ => rfl⟩

/-- Property. Every element of the completed module of a row is the class of an object. -/
theorem exists_isClass (hD : (D : ℤ) = C.index) (x : Completion col r) :
    ∃ X : Cat C Q D (labels C w r), IsClass Q D col X x := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    ((FloerLinks.Webster.span_projectiveVector_eq_top col r).ge (Submodule.mem_top (x := x)))
  have hc : ∀ ν ∉ c.splitSupport, ∀ t, c.split ν t = 0 := fun ν hν t => by
    rw [Classical.not_not.1 (mt (c.mem_splitSupport_iff_nonzero ν).2 hν), Finsupp.zero_apply]
  obtain ⟨X, hX⟩ := FloerLinks.Webster.exists_isClass_finsum (Q := Q) (D := D) col r hD
    (fun ν t => c.split ν t) (c.splitSupport.finite_toSet.subset fun ν ⟨t, ht⟩ =>
      by_contra fun hν => ht (hc ν hν t))
  refine ⟨X, (congrArg (IsClass Q D col X) ((finsum_eq_sum_of_support_subset _
    (s := c.splitSupport) fun ν hν => by_contra fun h => hν
      (finsum_eq_zero_of_forall_eq_zero fun t => ?_)).trans ((Finset.sum_congr rfl fun ν _ =>
        (finsum_eq_sum_of_fintype _).trans ?_).trans (Finsupp.sigma_sum _ _).symm))).mp hX⟩
  · exact (congrArg (· ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t) (hc ν h t)).trans
      (TensorProduct.zero_tmul _ _)
  · refine (Finset.sum_congr rfl fun t _ => ?_).trans (Finsupp.sum_fintype (c.split ν) (fun t b =>
      b • ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r))
        fun _ => zero_smul _ _).symm
    exact ((TensorProduct.smul_tmul' _ (1 : QSeries) _).trans (by rw [smul_eq_mul, mul_one])).symm

/-- Property. Classes add up on exact triangles, as in a Grothendieck group. -/
theorem isClass_exactTriangle {X Y Z : Cat C Q D (labels C w r)} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ (shiftAll C Q D (labels C w r) 0 1).obj X} (hT : IsExactTriangle C Q D f g h)
    {x z : Completion col r} (hx : IsClass Q D col X x) (hz : IsClass Q D col Z z) :
    IsClass Q D col Y (x + z) :=
  FurtherTheory.Webster.isClass_add_of_isExactTriangle hT hx hz

/-- Property (p. 6). The class of `X(a)[t]` is that of `X` times `(-1)^t q^(a/D)`, if this is a
power of the variable `T = q^(1/det C)`. -/
theorem isClass_shiftAll {X : Cat C Q D (labels C w r)} {x : Completion col r}
    (hx : IsClass Q D col X x) {a b : ℤ} (hab : a * C.index = b * D) (t : ℤ) :
    IsClass Q D col ((shiftAll C Q D (labels C w r) a t).obj X)
      ((((t.negOnePow : ℤ) : QSeries) * algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T b)) • x) :=
  FloerLinks.Webster.isClass_shiftAll hx hab t

/-- Property (p. 6). The shift `(1)` of the source, by `D` units, multiplies the class by `q`. -/
theorem isClass_shift_q {X : Cat C Q D (labels C w r)} {x : Completion col r}
    (hx : IsClass Q D col X x) :
    IsClass Q D col ((shiftAll C Q D (labels C w r) D 0).obj X)
      (algebraMap ℤ[T;T⁻¹] QSeries (S.q : ℤ[T;T⁻¹]) • x) := by
  have h := isClass_shiftAll col Q D r hx (mul_comm (D : ℤ) C.index) 0
  rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul] at h
  rwa [STData_q (S := S)]

/-- Property. The homology of a link is the cohomology of `Φ(k)` for every functor `Φ` of its
diagram, and spaces that are this for one functor are the homology, up to isomorphism. -/
theorem linkHomology_unique {r₀ s₀ : Fin 0 → (I → ℕ) × Bool} (L : Diagram r₀ s₀)
    {Φ : Cat C Q D (labels C w r₀) ⥤ Cat C Q D (labels C w s₀)}
    (h : IsDiagramFunctor C D Q w L Φ) (i j : ℤ) (V : ModuleCat k) :
    Nonempty (V ≅ cohomologyOfUnit C Q D Φ i j) ↔
      Nonempty (V ≅ (linkHomology C w Q D L).obj ⟨i, j⟩) :=
  let e := (nonempty_linkHomology_iso C w Q D L h i j).some
  ⟨fun ⟨f⟩ => ⟨f ≪≫ e.symm⟩, fun ⟨f⟩ => ⟨f ≪≫ e⟩⟩

/-- Property. If the functor of a diagram is followed by `(a)[t]`, its cohomology in the bidegree
`(i, j)` is the homology of the link in `(i + t, j + a)`. -/
theorem nonempty_shiftAll_linkHomology_iso {r₀ s₀ : Fin 0 → (I → ℕ) × Bool} (L : Diagram r₀ s₀)
    {Φ : Cat C Q D (labels C w r₀) ⥤ Cat C Q D (labels C w s₀)}
    (h : IsDiagramFunctor C D Q w L Φ) (a t i j : ℤ) :
    Nonempty (cohomologyOfUnit C Q D (Φ ⋙ shiftAll C Q D (labels C w s₀) a t) i j ≅
      (linkHomology C w Q D L).obj ⟨i + t, j + a⟩) :=
  (FloerLinks.Webster.nonempty_cohomology_shift_iso C Q D _ _ a t i j _).map fun e =>
    e ≪≫ (nonempty_linkHomology_iso C w Q D L h (i + t) (j + a)).some.symm

/-- Example (p. 33). On `k[y]/(y²)` the module on which `y` acts by zero has as class the
series `∑ (-1)^n q^(-2 d_i n)`, inverse to the graded dimension, times the vector of the triple
with the black strand on the right. -/
theorem isClass_dualNumbers (hD : (D : ℤ) = C.index) {k₁ : Type u} [Field k₁]
    (Q₁ : I → I → MvPolynomial (Fin 2) k₁) [Fact (IsParameterPolynomials C Q₁)]
    (r₁ : Fin 1 → (I → ℕ) × Bool) (i : I) (hm : labels C w r₁ 0 i = 2) :
    ∃ f : QSeries,
      (∀ n : ℕ, QSeries.coeff f (2 * (C.index * C.d i) * n) = (-1) ^ n) ∧
      f * gram C Q₁ D (labels C w r₁) (StendhalTriple.oneRight (labels C w r₁) i)
          (StendhalTriple.oneRight (labels C w r₁) i) = 1 ∧
      IsClass Q₁ D col
        (ShortProofs.WebsterClass.moduleObject C Q₁ D (labels C w r₁)
          (TensorProductAlgebra.trivialOne (form C D) (symmetrizer C D) Q₁ (labels C w r₁) i hm))
        (f ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r₁ (StendhalTriple.oneRight (labels C w r₁) i) :
          Completion col r₁) := by
  obtain ⟨f, h₁, -, h₂, h₃⟩ :=
    ShortProofs.WebsterClass.isClass_moduleObject_trivialOne col Q₁ D r₁ i hm hD
  rw [symmetrizer, hD] at h₁
  exact ⟨f, h₁, h₂, h₃⟩

/-- Property. The homology of a link is finite-dimensional in each bidegree, and for each of the
degrees only finitely many values of the other give spaces that are not zero. -/
theorem linkHomology_finite {r₀ s₀ : Fin 0 → (I → ℕ) × Bool} (L : Diagram r₀ s₀)
    {Φ : Cat C Q D (labels C w r₀) ⥤ Cat C Q D (labels C w s₀)}
    (h : IsDiagramFunctor C D Q w L Φ) :
    (∀ i j, Module.Finite k ((linkHomology C w Q D L).obj ⟨i, j⟩)) ∧
    (∀ i, {j | ¬Subsingleton ((linkHomology C w Q D L).obj ⟨i, j⟩)}.Finite) ∧
    ∀ j, {i | ¬Subsingleton ((linkHomology C w Q D L).obj ⟨i, j⟩)}.Finite :=
  FloerLinks.Webster.linkHomology_degreewise_finite L h

/-- Property. The homology of a link has exactly one Poincaré series. -/
theorem existsUnique_poincareSeries {r₀ s₀ : Fin 0 → (I → ℕ) × Bool} (L : Diagram r₀ s₀)
    {Φ : Cat C Q D (labels C w r₀) ⥤ Cat C Q D (labels C w s₀)}
    (h : IsDiagramFunctor C D Q w L Φ) :
    ∃! P : LaurentSeries ℤ[T;T⁻¹], ∀ m j : ℤ, (P.coeff m).coeff (-j) =
      (m.negOnePow : ℤ) * (Module.finrank k ((linkHomology C w Q D L).obj ⟨-m, j⟩) : ℤ) :=
  KhovanovStudies.WebsterClasses.existsUnique_poincareSeries L h

/-- Non-example. On `k[y]/(y²)` the vector of the triple is not the class of the module on which
`y` acts by zero. -/
theorem not_isClass_dualNumbers (hD : (D : ℤ) = C.index) {k₁ : Type u} [Field k₁]
    (Q₁ : I → I → MvPolynomial (Fin 2) k₁) [Fact (IsParameterPolynomials C Q₁)] (μ : I → ℕ)
    (i : I) (hm : labels C w ![(μ, true)] 0 i = 2) :
    ¬IsClass Q₁ D col
        (ShortProofs.WebsterClass.moduleObject C Q₁ D (labels C w ![(μ, true)])
          (TensorProductAlgebra.trivialOne (form C D) (symmetrizer C D) Q₁
            (labels C w ![(μ, true)]) i hm))
        ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col ![(μ, true)]
          (StendhalTriple.oneRight (labels C w ![(μ, true)]) i) :
            Completion col ![(μ, true)]) :=
  ShortProofs.WebsterClass.not_isClass_moduleObject_trivialOne_one col Q₁ D μ i hm hD

end Integral

/-- Value. The minuscule colours of type `B₂` are `0` and the weight of the spin module. -/
theorem isMinuscule_typeB2_iff {hC : CartanDatum.typeB2.IsFiniteType}
    {hN : CartanDatum.typeB2.IsNormalized} {w : List (Fin 2)}
    {S : STData CartanDatum.typeB2 hC hN w} (col : Colouring CartanDatum.typeB2 hC hN S.q w)
    (μ : Fin 2 → ℕ) : col.IsMinuscule μ ↔ μ 0 ≤ 1 ∧ μ 1 = 0 := by
  rw [isMinuscule_iff_forall_coroot]
  refine ⟨fun h => ?_, fun ⟨h0, h1⟩ g hg i => ?_⟩
  · have h0 := h 1 (one_mem _)
    have h1 := (h _ (CartanDatum.typeB2.simpleReflectionEquiv_mem 1) 0).2
    rw [CartanDatum.simpleReflectionEquiv_apply, CartanDatum.simpleReflection, Pi.sub_apply,
      Pi.smul_apply, show CartanDatum.typeB2.simpleRoot 1 0 = -2 by decide] at h1
    have := (h0 0).2
    have := (h0 1).2
    simp only [LinearEquiv.coe_one, id_eq, smul_eq_mul] at *
    omega
  · obtain ⟨h2, h3⟩ : (g (fun j => (μ j : ℤ)) 1 = 0 ∨
          g (fun j => (μ j : ℤ)) 0 + g (fun j => (μ j : ℤ)) 1 = 0) ∧
        (g (fun j => (μ j : ℤ)) 0 = μ 0 ∨ g (fun j => (μ j : ℤ)) 0 = -μ 0) := by
      refine CartanDatum.typeB2.weylGroup_induction (p := fun g =>
        (g (fun j => (μ j : ℤ)) 1 = 0 ∨ g (fun j => (μ j : ℤ)) 0 + g (fun j => (μ j : ℤ)) 1 = 0) ∧
          (g (fun j => (μ j : ℤ)) 0 = μ 0 ∨ g (fun j => (μ j : ℤ)) 0 = -μ 0)) ?_ ?_ hg
      · exact ⟨Or.inl (by simp [h1]), Or.inl rfl⟩
      · intro i g _ ih
        simp only [LinearEquiv.mul_apply, CartanDatum.simpleReflectionEquiv_apply,
          CartanDatum.simpleReflection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        generalize g (fun j => (μ j : ℤ)) = y at ih ⊢
        fin_cases i
        · simp only [Fin.zero_eta, show CartanDatum.typeB2.simpleRoot 0 0 = 2 by decide,
            show CartanDatum.typeB2.simpleRoot 0 1 = -1 by decide]
          omega
        · simp only [Fin.mk_one, show CartanDatum.typeB2.simpleRoot 1 0 = -2 by decide,
            show CartanDatum.typeB2.simpleRoot 1 1 = 2 by decide]
          omega
    fin_cases i
    · exact ⟨by simp only [Fin.zero_eta]; omega, by simp only [Fin.zero_eta]; omega⟩
    · exact ⟨by simp only [Fin.mk_one]; omega, by simp only [Fin.mk_one]; omega⟩

section Simple

variable {I k : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)
  [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D]
  [Fact (IsParameterPolynomials C Q)]

/-- For two red strands and one black strand `i`, the module `M` has dimension one, in degree zero,
at the sequence with the black strand on the right of both (`p = 0`) or between them (`p = 1`), and
is zero elsewhere. -/
def IsSimpleAt {ls : Fin 2 → I → ℕ} {i : I} (p : Fin 2) (M : Mod C Q D ls ({i} : Multiset I)) :
    Prop :=
  ∀ s j, Module.finrank k ((piece C Q D ls s j).obj M) =
    if (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = p ∧ j = 0 then 1 else 0

/-- Value. On two upward strands whose colours are `1` at `i`, with one black strand `i`, the simple
module of the black strand at the right end has the class `F_i v₁ ⊗ v₀`, and that of the black
strand between the red ones has the class `v₁ ⊗ F_i v₀ - q^(-d_i) F_i v₁ ⊗ v₀`. -/
theorem exists_isClass_simple (hD : (D : ℤ) = C.index) (μ₀ μ₁ : I → ℕ) (i : I) (h₀ : μ₀ i = 1)
    (h₁ : μ₁ i = 1) :
    let r : Fin 2 → (I → ℕ) × Bool := ![(μ₀, true), (μ₁, true)]
    let v₀ := col.vec μ₀
    let v₁ := col.vec μ₁
    let Fv₀ := actF i (col.obj μ₀).obj v₀
    let Fv₁ := actF i (col.obj μ₁).obj v₁
    ∃ M : Fin 2 → Mod C Q D (labels C w r) ({i} : Multiset I), (∀ p, IsSimpleAt Q D p (M p)) ∧
      IsClass Q D col (moduleObject C Q D _ (M 0)) (toCompletion col r (Fv₁ ⊗ₜ[ℤ[T;T⁻¹]] v₀)) ∧
      IsClass Q D col (moduleObject C Q D _ (M 1)) (toCompletion col r
        (v₁ ⊗ₜ[ℤ[T;T⁻¹]] Fv₀ - (S.q ^ (-(C.d i : ℤ))).val • Fv₁ ⊗ₜ[ℤ[T;T⁻¹]] v₀)) := by
  intro r v₀ v₁ _ _
  let F := fun X : LusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q =>
    X.ρ (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum _ S.q i 1)
  have hl : ∀ m, labels C w r m i = 1 := Fin.forall_fin_two.2 ⟨h₀, h₁⟩
  let G := ReductiveDatum.simplyConnected C hC hN
  let t₁ := StendhalTriple.onePos (labels C w r) i 1
  let t₂ := StendhalTriple.onePos (labels C w r) i 2
  let d := symmetrizer C D i
  have hkap : ∀ (p : ℕ) (m : Fin 2), ((StendhalTriple.onePos (labels C w r) i p).kappa m : ℕ) =
    if (m : ℕ) < p then 0 else 1 := StendhalTriple.onePos_kappa
  have hp₁ : projectiveVector col r t₁ = v₁ ⊗ₜ[ℤ[T;T⁻¹]] F (col.obj μ₀).obj v₀ :=
    projectiveVector_middle col μ₀ μ₁ i t₁ (hkap 1 0) (hkap 1 1)
  have hq : (LaurentPolynomial.T (-d) : ℤ[T;T⁻¹]) =
      ((S.q ^ (-(C.d i : ℤ)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
    rw [ShortProofs.WebsterClass.val_zpow_q, ← hD]
    congr 1
    simp [d, symmetrizer]
  have hp₂ : projectiveVector col r t₂ = (LaurentPolynomial.T (-d) : ℤ[T;T⁻¹]) •
      (v₁ ⊗ₜ[ℤ[T;T⁻¹]] F (col.obj μ₀).obj v₀) + F (col.obj μ₁).obj v₁ ⊗ₜ[ℤ[T;T⁻¹]] v₀ := by
    refine (projectiveVector_both col μ₀ μ₁ i t₂ (hkap 2 1)).trans ?_
    refine (LusztigRep.tensor_F_one_apply_tmul (col.obj μ₁).obj (col.obj μ₀).obj i v₁ v₀).trans ?_
    have hK := (col.obj μ₁).obj.K_apply (-G.latticeDatum.root i) _ v₁ (col.vec_mem μ₁)
    rw [hK, LusztigRep.zpow_neg_latticeDatum_root]
    have hv : (S.q ^ C.d i) ^ G.coroot i (fun i => (μ₁ i : ℤ)) = S.q ^ (C.d i : ℤ) := by
      rw [show G.coroot i (fun i => (μ₁ i : ℤ)) = 1 by
        show (μ₁ i : ℤ) = 1
        rw [h₁, Nat.cast_one], zpow_one, zpow_natCast]
    rw [show G.cartan.d i = C.d i from rfl, hv, ← zpow_neg, hq]
    rfl
  have key₁ : ∀ (V : Type) [AddCommGroup V] [Module ℤ[T;T⁻¹] V] (t : ℤ[T;T⁻¹]) (x y : V),
      (1 : ℤ[T;T⁻¹]) • (t • x + y) + -t • x = y := fun V _ _ t x y => by module
  have key₂ : ∀ (V : Type) [AddCommGroup V] [Module ℤ[T;T⁻¹] V] (t t' : ℤ[T;T⁻¹]) (x y : V),
      t' = t * t → (1 + t') • x + -t • (t • x + y) = x - t • y := fun V _ _ t t' x y h => by
    subst h
    module
  have hcl : ∀ (a b : ℤ[T;T⁻¹]) (x y : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V),
      (algebraMap _ QSeries a ⊗ₜ[ℤ[T;T⁻¹]] x + algebraMap _ QSeries b ⊗ₜ[ℤ[T;T⁻¹]] y :
        Completion col r) = (1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] (a • x + b • y) := fun a b x y => by
    have h : ∀ (c : ℤ[T;T⁻¹]) z, (algebraMap _ QSeries c ⊗ₜ[ℤ[T;T⁻¹]] z : Completion col r) =
        (1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] (c • z) := fun c z => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact TensorProduct.smul_tmul c (1 : QSeries) z
    rw [h, h]
    exact (TensorProduct.tmul_add _ _ _).symm
  have hd : algebraMap _ QSeries (-LaurentPolynomial.T (-d) : ℤ[T;T⁻¹]) = -QSeries.single d 1 := by
    rw [map_neg, FloerLinks.Webster.algebraMap_T_eq_single, neg_neg]
  have hdd : algebraMap _ QSeries (1 + LaurentPolynomial.T (-(2 * d)) : ℤ[T;T⁻¹]) =
      1 + QSeries.single (2 * d) 1 := by
    rw [map_add, map_one, FloerLinks.Webster.algebraMap_T_eq_single, neg_neg]
  refine ⟨![FurtherTheory.WebsterClass.simpleModule Q D _ i (fun m => (hl m).ge) le_rfl two_ne_zero,
    FurtherTheory.WebsterClass.simpleModule Q D _ i (fun m => (hl m).ge) one_le_two one_ne_zero],
    fun p s j => ?_, ?_, ?_⟩
  · have hs := s.pos_le
    have h0 := hkap s.pos 0
    have h1 := hkap s.pos 1
    rw [← s.eq_onePos] at h0 h1
    fin_cases p
    all_goals
      refine (FurtherTheory.WebsterClass.finrank_piece_simpleModule Q D _ i _ _ _ s j).trans ?_
      rw [h0, h1]
      obtain h | h | h : s.pos = 0 ∨ s.pos = 1 ∨ s.pos = 2 := by omega
      all_goals simp [h]
  · have h := FurtherTheory.WebsterClass.isClass_moduleObject_add col Q D hD _ t₂ t₁
      (algebraMap ℤ[T;T⁻¹] QSeries 1) (algebraMap _ QSeries (-LaurentPolynomial.T (-d) : ℤ[T;T⁻¹]))
      fun s => by
        rw [(FurtherTheory.WebsterClass.pieceSeries_simpleModule_two Q D _ i hl s).1, hd, map_one,
          one_mul, neg_mul, sub_eq_add_neg]
    refine Eq.subst (motive := IsClass Q D col _) ((hcl _ _ _ _).trans (congrArg _ ?_)) h
    rw [hp₁, hp₂]
    exact key₁ _ _ _ _
  · have h := FurtherTheory.WebsterClass.isClass_moduleObject_add col Q D hD _ t₁ t₂
      (algebraMap _ QSeries (1 + LaurentPolynomial.T (-(2 * d)) : ℤ[T;T⁻¹]))
      (algebraMap _ QSeries (-LaurentPolynomial.T (-d) : ℤ[T;T⁻¹])) fun s => by
        rw [(FurtherTheory.WebsterClass.pieceSeries_simpleModule_two Q D _ i hl s).2, hd, hdd,
          neg_mul, sub_eq_add_neg]
    refine Eq.subst (motive := IsClass Q D col _) ((hcl _ _ _ _).trans (congrArg _ ?_)) h
    rw [hp₁, hp₂, ← hq]
    exact key₂ _ _ _ _ _ (by rw [← LaurentPolynomial.T_add]; congr 1; ring)

end Simple

/-- Property. For `𝔰𝔩₂` two colourings differ by exactly one isomorphism keeping the highest
weight vectors: so two copies of a Weyl module are not the module of a colour. -/
theorem existsUnique_colouring_equiv_sl2 :
    ∀ {hC : (CartanDatum.typeA 1).IsFiniteType} {hN : (CartanDatum.typeA 1).IsNormalized}
      {S : STData (CartanDatum.typeA 1) hC hN [0]}
      (col col' : Colouring (CartanDatum.typeA 1) hC hN S.q [0]) (μ : Fin 1 → ℕ),
      ∃! g : (col.obj μ).obj.V ≃ₗ[ℤ[T;T⁻¹]] (col'.obj μ).obj.V,
        g (col.vec μ) = col'.vec μ ∧
          ∀ a z, g ((col.obj μ).obj.ρ a z) = (col'.obj μ).obj.ρ a (g z) :=
  fun col col' μ => (existsUnique_colouring_equiv col col' μ).1

/-- Property. On the vector representation of `𝔰𝔩₂` every object has exactly one class. -/
theorem existsUnique_isClass_sl2 {hC : (CartanDatum.typeA 1).IsFiniteType}
    {hN : (CartanDatum.typeA 1).IsNormalized} {S : STData (CartanDatum.typeA 1) hC hN [0]}
    (col : Colouring (CartanDatum.typeA 1) hC hN S.q [0]) {k : Type v} [Field k]
    (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D]
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)]
    (hD : (D : ℤ) = (CartanDatum.typeA 1).index)
    (X : Cat (CartanDatum.typeA 1) Q D
      (labels (CartanDatum.typeA 1) [0] ![((fun _ => 1 : Fin 1 → ℕ), true)])) :
    ∃! x, IsClass Q D col X x :=
  ShortProofs.WebsterClass.existsUnique_isClass_vector col Q D hD X

section Completions

/-- A module `M` over the Laurent series in `q^(-1/D)` is, by the map `f`, the completion of a
module with the basis `b` in the topology in which the powers of `q^(-1/D)` tend to zero: there are
neighbourhoods `U N` of zero, moved on by the variable of the series, in which `f` sends the
combinations of the `q^(-j/D) b i` with `j ≥ N` and nothing else; the image of `f` is dense, and a
sequence whose steps tend to zero has one limit. -/
def IsAdicCompletion {V ι : Type*} [AddCommGroup V] [Module ℤ[T;T⁻¹] V]
    (b : Module.Basis ι ℤ[T;T⁻¹] V) (M : Type*) [AddCommGroup M] [Module QSeries M]
    (f : V → M) : Prop :=
  ∃ U : ℕ → AddSubgroup M,
    (∀ N v, f v ∈ U N ↔ ∀ i, ∀ j < (N : ℤ), (b.repr v i).coeff (-j) = 0) ∧
    (∀ N x, QSeries.single 1 1 • x ∈ U (N + 1) ↔ x ∈ U N) ∧
    (∀ N x, ∃ v, x - f v ∈ U N) ∧
    ∀ x : ℕ → M, (∀ N, x (N + 1) - x N ∈ U N) → ∃! y, ∀ N, y - x N ∈ U N

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)
  {n : ℕ} (r : Fin n → (I → ℕ) × Bool)

/-- Property (p. 6, p. 33). The completed module of a row is the completion of the module of the row
in the topology in which the powers of `q^(-1/D)` tend to zero, and `q^(-1/D)` acts on it as the
variable of the series. -/
theorem isAdicCompletion_completion {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℤ[T;T⁻¹] (RibbonDiagramB.obj (rowObj col.obj r)).obj.V) :
    IsAdicCompletion b (Completion col r) (toCompletion col r) ∧
      ∀ v, toCompletion col r ((LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • v) =
        QSeries.single 1 1 • toCompletion col r v := by
  refine ⟨FurtherTheory.WebsterCompletion.exists_filtration_series b, fun v => ?_⟩
  have h : (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • (1 : QSeries) =
      QSeries.single 1 1 • (1 : QSeries) := by
    rw [Algebra.smul_def, smul_eq_mul]
    exact congrArg (· * (1 : QSeries)) (FloerLinks.Webster.algebraMap_T_eq_single (-1))
  exact (TensorProduct.smul_tmul _ _ _).symm.trans (congrArg (· ⊗ₜ[ℤ[T;T⁻¹]] v) h)

/-- Property (p. 6). The coproduct of the source for `q⁻¹` is that of the modules of the colours:
`K_i⁻¹`, `E_i K_i⁻¹` and `K_i F_i` act as `K_i`, `E_i` and `F_i` for `q⁻¹`, and on a tensor product
by `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i` and `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem coproduct_inverse (μ ν : I → ℕ) (i : I) (v : (col.obj μ).obj.V) (u : (col.obj ν).obj.V) :
    let X := (col.obj μ).obj
    let Y := (col.obj ν).obj
    (∀ x, v ∈ X.weight x → inverseK i X v = ((S.q⁻¹ ^ (ReductiveDatum.simplyConnected C hC
        hN).latticeDatum.root i x : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • v) ∧
      inverseE i (MonoidalCategoryStruct.tensorObj X Y) (v ⊗ₜ[ℤ[T;T⁻¹]] u) =
        inverseE i X v ⊗ₜ[ℤ[T;T⁻¹]] u + inverseK i X v ⊗ₜ[ℤ[T;T⁻¹]] inverseE i Y u ∧
      inverseF i (MonoidalCategoryStruct.tensorObj X Y) (v ⊗ₜ[ℤ[T;T⁻¹]] u) =
        inverseF i X v ⊗ₜ[ℤ[T;T⁻¹]] actK i Y u + v ⊗ₜ[ℤ[T;T⁻¹]] inverseF i Y u :=
  FurtherTheory.WebsterCompletion.coproduct_inverse _ _ i v u

/-- Property. The quantum group acts on the completed module of a row, in exactly one way that
extends its action on the tensor product of the ends. -/
theorem existsUnique_action_completion :
    ∃! ρ : RestrictedUq (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q →+*
        Module.End QSeries (Completion col r),
      ∀ a v, ρ a (toCompletion col r v) =
        toCompletion col r ((RibbonDiagramB.obj (rowObj col.obj r)).obj.ρ a v) :=
  FurtherTheory.WebsterCompletion.existsUnique_action_baseChange
    (RibbonDiagramB.obj (rowObj col.obj r)).obj.ρ.toRingHom

/-- Property. The rank of the completed module of a row is the product of the ranks of the modules
of its ends. -/
theorem finrank_completion :
    Module.finrank QSeries (Completion col r) =
      ∏ a, Module.finrank ℤ[T;T⁻¹] (col.obj (r a).1).obj.V :=
  FurtherTheory.WebsterCompletion.finrank_completion col r

/-- Value. For `𝔰𝔩₂` and the colours `m_a` that rank is the product of the `m_a + 1`. -/
theorem finrank_completion_sl2 {hC : (CartanDatum.typeA 1).IsFiniteType}
    {hN : (CartanDatum.typeA 1).IsNormalized} {S : STData (CartanDatum.typeA 1) hC hN [0]}
    (col : Colouring (CartanDatum.typeA 1) hC hN S.q [0]) (r : Fin n → (Fin 1 → ℕ) × Bool) :
    Module.finrank QSeries (Completion col r) = ∏ a, ((r a).1 0 + 1) := by
  rw [finrank_completion]
  refine Finset.prod_congr rfl fun a _ => ?_
  obtain ⟨g, -⟩ := (existsUnique_colouring_equiv_sl2 col (sl2Colouring S.q) (r a).1).exists
  exact g.finrank_eq.trans (Module.finrank_fin_fun ℤ[T;T⁻¹])

end Completions

section TrivialUnknot

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]

open FoamCat.Webster in
omit [Fintype I] [NeZero D] in
/-- The two descriptions of the ground field on the empty row agree. -/
theorem nonempty_unitObject_iso_unitObj (ls : Fin 0 → I → ℕ) :
    Nonempty (unitObject C Q D ls ≅ unitObj C Q D ls) := by
  refine ⟨Pi.isoMk fun ν => ?_⟩
  by_cases hν : ν = 0
  · subst hν
    have h0 : unitObj C Q D ls 0 =
        (scaledQuasiIso C Q D ls 0).Q.obj ⟨_, scaledComplexes_unit C Q D ls⟩ := dif_pos rfl
    refine (scaledQuasiIso C Q D ls 0).Q.mapIso
      ((ObjectProperty.fullyFaithfulι _).preimageIso ?_) ≪≫ eqToIso h0.symm
    refine HomologicalComplex.Hom.isoOfComponents (fun i => ?_) fun i j _ => ?_
    · by_cases hi : i = 0
      · exact eqToIso (by subst hi; rfl) ≪≫
          HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (0 : ℤ) _ i hi ≪≫
          eqToIso (if_pos hi).symm
      · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).iso (by
          show IsZero (if i = 0 then regularZero (form C D) (symmetrizer C D) Q ls
            else GradedModuleCatB.fdZero k _)
          rw [if_neg hi]
          exact (IsZero.iff_id_eq_zero _).2
            (ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun _ => rfl)))
    · exact (comp_zero).trans (zero_comp).symm
  · have := TensorProductAlgebra.subsingleton_of_no_red (Q := Q) (lam := ls) hν
    exact IsZero.iso (isZero_of_subsingleton C Q D ls ν _ fun i =>
        Module.subsingleton (TensorProductAlgebra Q ls ν) _) (isZero_unitObj C Q D ls hν)

/-- Value. The homology of the unknot of the trivial colour is not zero at `(0, 0)` and is zero
in the other homological degrees. -/
theorem linkHomology_trivialUnknot [Subsingleton I] (i : I) {r : Fin 2 → (I → ℕ) × Bool}
    (hr : ∀ a, (r a).1 = fun _ => 0)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) :
    ¬IsZero ((linkHomology C [i] Q D (.cup r 0 h (.cap r 0 h (.nil _)))).obj ⟨0, 0⟩) ∧
      ∀ p : ℤ, p ≠ 0 → ∀ j : ℤ,
        IsZero ((linkHomology C [i] Q D (.cup r 0 h (.cap r 0 h (.nil _)))).obj ⟨p, j⟩) := by
  obtain ⟨Φ, hΦ⟩ := KhovanovStudies.WebsterDiagram.exists_isDiagramFunctor_trivialUnknot C D Q i hr h
  obtain ⟨g₁, g₂⟩ := KhovanovStudies.WebsterDiagram.cohomology_trivialUnknot C D Q i hr h hΦ
    (emptyTriple _)
  obtain ⟨e⟩ := nonempty_unitObject_iso_unitObj (C := C) (Q := Q) (D := D)
    (labels C [i] (r ∘ gapSkip (0 : Fin 1)))
  let e' : (Φ.obj (unitObject C Q D _)) (0 : Multiset I) ≅ (Φ.obj (unitObj C Q D _)) 0 :=
    (Pi.eval _ (0 : Multiset I)).mapIso (Φ.mapIso e)
  have e'' (p j : ℤ) := (nonempty_linkHomology_iso C [i] Q D _ hΦ p j).some
  exact ⟨fun hz => g₁ (hz.of_iso ((cohomology C Q D _ _ 0 0).mapIso e'.symm ≪≫ (e'' 0 0).symm)),
    fun p hp j => (g₂ p hp j).of_iso (e'' p j ≪≫ (cohomology C Q D _ _ p j).mapIso e')⟩

end TrivialUnknot

section FundamentalUnknot

/-- The diagram of the unknot: a cup and a cap. -/
abbrev unknot {I : Type u} (r : Fin 2 → (I → ℕ) × Bool)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) :
    Diagram (r ∘ gapSkip (0 : Fin 1)) (r ∘ gapSkip (0 : Fin 1)) :=
  .cup r 0 h (.cap r 0 h (.nil _))

variable {I k : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]

/-- Value. For one letter the homology of the unknot of the colour `1`, in either orientation, is
one-dimensional in the bidegrees `(1, -D d_i)` and `(-1, D d_i)` and zero in the others. -/
theorem finrank_linkHomology_fundamentalUnknot [Subsingleton I] (i : I)
    {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 1)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) (p j : ℤ) :
    Module.finrank k ((linkHomology C [i] Q D (unknot r h)).obj ⟨p, j⟩) =
      if p = 1 ∧ j = -(D * C.d i : ℤ) ∨ p = -1 ∧ j = (D * C.d i : ℤ) then 1 else 0 := by
  obtain ⟨Φ, hΦ⟩ :=
    KhovanovStudies.WebsterDiagram.exists_isDiagramFunctor_fundamentalUnknot C D Q i hr h
  obtain ⟨e⟩ := nonempty_unitObject_iso_unitObj (C := C) (Q := Q) (D := D)
    (labels C [i] (r ∘ gapSkip (0 : Fin 1)))
  rw [← KhovanovStudies.WebsterDiagram.finrank_cohomology_fundamentalUnknot C D Q i hr h hΦ
    (emptyTriple _) p j]
  exact ((nonempty_linkHomology_iso C [i] Q D _ hΦ p j).some ≪≫ (cohomology C Q D _ _ p j).mapIso
      ((Pi.eval _ (0 : Multiset I)).mapIso (Φ.mapIso e))).toLinearEquiv.finrank_eq

/-- Value. The Euler characteristic of that homology is `-1` in the internal degrees `±D d_i` and
zero in the others: with `q` of degree `D` and `d_i = 1` this is `-(q + q⁻¹)`. -/
theorem eulerCharacteristic_fundamentalUnknot [Subsingleton I] (i : I)
    {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 1)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) (j : ℤ) :
    ∑ᶠ p : ℤ, (p.negOnePow : ℤ) *
        (Module.finrank k ((linkHomology C [i] Q D (unknot r h)).obj ⟨p, j⟩) : ℤ) =
      if j = -(D * C.d i : ℤ) ∨ j = (D * C.d i : ℤ) then -1 else 0 := by
  have hpos : (0 : ℤ) < D * C.d i := by
    have := NeZero.ne D
    have := C.d_pos i
    positivity
  simp only [finrank_linkHomology_fundamentalUnknot i hr h]
  rw [finsum_eq_sum_of_support_subset _ (s := {1, -1}) fun p hp => ?_]
  · rw [Finset.sum_pair (by decide)]
    simp only [Int.negOnePow_one, Int.negOnePow_neg, Units.val_neg, Units.val_one, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    generalize ((D : ℤ) * (C.d i : ℤ)) = X at hpos ⊢
    have hX : X ≠ -X := by omega
    by_cases h₁ : j = -X <;> by_cases h₂ : j = X <;> simp_all
  · simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, Nat.cast_eq_zero] at hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hp'
    simp only [not_or] at hp'
    exact hp.2 (if_neg (by tauto))

end FundamentalUnknot

/-- Value. For `𝔰𝔩₂`, with degrees in units of `1 / 2`, the homology of the unknot of the colour `1`
is one-dimensional in the bidegrees `(1, -2)` and `(-1, 2)` and zero in the others. -/
theorem finrank_linkHomology_unknot_sl2 {k : Type} [Field k]
    (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] {r : Fin 2 → (Fin 1 → ℕ) × Bool}
    (hr : ∀ a, (r a).1 = fun _ => 1) (h) (p j : ℤ) :
    Module.finrank k ((linkHomology (CartanDatum.typeA 1) [0] Q 2 (unknot r h)).obj ⟨p, j⟩) =
      if p = 1 ∧ j = -2 ∨ p = -1 ∧ j = 2 then 1 else 0 :=
  finrank_linkHomology_fundamentalUnknot 0 hr h p j

/-- Value. Read at a proof and two degrees, the homology of the unknot of the colour `1` for `𝔰𝔩₂`
has the cohomological degree first. -/
theorem finrank_linkHomology_unknot_apply {k : Type} [Field k]
    (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] {r : Fin 2 → (Fin 1 → ℕ) × Bool}
    (hr : ∀ a, (r a).1 = fun _ => 1) (h) (p j : ℤ) {P : Prop} (hP : P) :
    Module.finrank k (linkHomology (CartanDatum.typeA 1) [0] Q 2 (unknot r h) hP p j) =
      if p = 1 ∧ j = -2 ∨ p = -1 ∧ j = 2 then 1 else 0 :=
  finrank_linkHomology_fundamentalUnknot 0 hr h p j

/-! ### A diagram with a crossing -/

section CrossedUnknot

/-- The row of two ends after they have crossed. -/
abbrev crossedRow {X : Type*} (r : Fin 2 → X) : Fin 2 → X :=
  r ∘ ⇑(crossingPerm (l := 2) (0 : Fin (2 - 1)))⁻¹

/-- Two ends of one strand are exchanged by a crossing. -/
theorem crossedRow_succ {I : Type u} {r : Fin 2 → (I → ℕ) × Bool}
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) :
    crossedRow r (0 : Fin 1).succ =
      ((crossedRow r (0 : Fin 1).castSucc).1, !(crossedRow r (0 : Fin 1).castSucc).2) := by
  have h0 : crossedRow r (0 : Fin 1).castSucc = r (0 : Fin 1).succ := rfl
  have h1 : crossedRow r (0 : Fin 1).succ = r (0 : Fin 1).castSucc := rfl
  rw [h0, h1, h, Bool.not_not]

/-- The diagram of the unknot with one crossing: a cup, a positive crossing of its ends and a
cap. -/
abbrev crossedUnknot {I : Type u} (r : Fin 2 → (I → ℕ) × Bool)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) :
    Diagram (r ∘ gapSkip (0 : Fin 1)) (crossedRow r ∘ gapSkip (0 : Fin 1)) :=
  .cup r 0 h (.positive r (0 : Fin (2 - 1)) (.cap (crossedRow r) 0 (crossedRow_succ h) (.nil _)))

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]

open WebsterBraidingSanity in
/-- A cup, a positive crossing and a cap of strands labelled `0` take the ground field to a complex
whose cohomology is not zero at `(0, 0)` and is zero in the other homological degrees. -/
theorem cohomology_crossedCup {i : I} {ls : Fin 2 → I → ℕ} (hls : ls = fun _ _ => 0)
    {Φ₁ : Cat C Q D (ls ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ls}
    {Φ₂ : Cat C Q D ls ⥤ Cat C Q D (crossedRow ls)}
    {Φ₃ : Cat C Q D (crossedRow ls) ⥤ Cat C Q D (crossedRow ls ∘ gapSkip (0 : Fin 1))}
    (h₁ : IsCup C D Q [i] ls (0 : Fin 1) Φ₁)
    (h₂ : IsPositiveCrossing C D Q ls (0 : Fin (2 - 1)) Φ₂)
    (h₃ : IsCap C D Q [i] (crossedRow ls) (0 : Fin 1) Φ₃) (s) :
    ¬IsZero ((cohomology C Q D _ s 0 0).obj
        ((Φ₃.obj (Φ₂.obj (Φ₁.obj (unitObj C Q D _)))) (0 : Multiset I))) ∧
      ∀ p : ℤ, p ≠ 0 → ∀ j : ℤ, IsZero ((cohomology C Q D _ s p j).obj
        ((Φ₃.obj (Φ₂.obj (Φ₁.obj (unitObj C Q D _)))) (0 : Multiset I))) := by
  subst hls
  obtain ⟨e⟩ := nonempty_iso_of_isPositiveCrossing C D Q _ _ h₂ (isPositiveCrossing_id C D Q)
  have key := KhovanovStudies.WebsterDiagram.nonempty_iso_of_isCup_isCap C D Q i
    (ls := fun _ _ => 0) (by funext a x; fin_cases a <;> rfl) h₁ h₃ s
  let g := (Pi.eval _ (0 : Multiset I)).mapIso (Φ₃.mapIso (e.app (Φ₁.obj (unitObj C Q D _))))
  exact ⟨fun hz => key.1 (hz.of_iso ((cohomology C Q D _ s 0 0).mapIso g.symm)),
    fun p hp j => (key.2 p hp j).of_iso ((cohomology C Q D _ s p j).mapIso g)⟩

omit [Fintype I] [DecidableEq I] in
/-- The labels of two ends of the trivial colour are `0`. -/
theorem labels_eq_zero [Subsingleton I] (i : I) {r : Fin 2 → (I → ℕ) × Bool}
    (hr : ∀ a, (r a).1 = fun _ => 0) : labels C [i] r = fun _ _ => 0 := by
  rw [KhovanovStudies.WebsterDiagram.labels_trivial C i hr]
  funext a x
  fin_cases a <;> rfl

/-- The diagram has a functor if the crossing and the cap have functors. -/
theorem exists_isDiagramFunctor_crossedUnknot {w : List I} {r : Fin 2 → (I → ℕ) × Bool} (h)
    (h₂ : ∃ Φ₂, IsPositiveCrossing C D Q (labels C w r) (0 : Fin (2 - 1)) Φ₂)
    (h₃ : ∃ Φ₃, IsCap C D Q w (labels C w (crossedRow r)) (0 : Fin 1) Φ₃) :
    ∃ Φ, IsDiagramFunctor C D Q w (crossedUnknot r h) Φ := by
  obtain ⟨Φ₂, h₂⟩ := h₂
  obtain ⟨Φ₃, h₃⟩ := h₃
  let a : ℤ := D * twoRho C w (labels C w r (0 : Fin 1).castSucc)
  let t : ℤ := -(twoRhoCheck C w (labels C w r (0 : Fin 1).castSucc) : ℤ)
  exact ⟨emptyCup C D Q w (labels C w r) a t ⋙ Φ₂ ⋙ Φ₃, .cup 0 h _
    (emptyCup C D Q w (labels C w r) a t) (Φ₂ ⋙ Φ₃) _
    ⟨fun ν => ⟨_, isDerivedTensor_emptyCupBlock C D Q w _ ν,
      ⟨eqToIso (emptyCup_comp_eval C D Q w _ a t ν)⟩⟩,
      fun _ hμ X => isZero_emptyCup C D Q w _ a t hμ X⟩
    (.positive (0 : Fin (2 - 1)) _ Φ₂ Φ₃ _ h₂
      (.cap 0 (crossedRow_succ h) _ Φ₃ (𝟭 _) Φ₃ h₃ (.nil _ _ (Iso.refl _)) Φ₃.rightUnitor.symm)
      (Iso.refl _)) (Iso.refl _)⟩

/-- Value. A diagram with a crossing: the homology of the unknot of the trivial colour, drawn with
one positive crossing, is not zero at `(0, 0)` and is zero in the other homological degrees. -/
theorem linkHomology_crossedUnknot_trivial [Subsingleton I] (i : I)
    {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 0) (h) :
    ¬IsZero ((linkHomology C [i] Q D (crossedUnknot r h)).obj ⟨0, 0⟩) ∧
      ∀ p : ℤ, p ≠ 0 → ∀ j : ℤ,
        IsZero ((linkHomology C [i] Q D (crossedUnknot r h)).obj ⟨p, j⟩) := by
  have hl : labels C [i] r = fun _ _ => 0 := labels_eq_zero i hr
  have hl' : labels C [i] (crossedRow r) = trivialEnds :=
    KhovanovStudies.WebsterDiagram.labels_trivial C i fun a => hr _
  obtain ⟨Φ, hΦ⟩ := exists_isDiagramFunctor_crossedUnknot (C := C) (Q := Q) (D := D) (w := [i]) h
    (by rw [hl]; exact ⟨_, WebsterBraidingSanity.isPositiveCrossing_id C D Q⟩)
    (KhovanovStudies.WebsterDiagram.exists_isCap C D Q i hl')
  obtain ⟨Φ₁, Φ', h₁, h', ⟨e⟩⟩ := KhovanovStudies.WebsterDiagram.factors_of_isDiagramFunctor hΦ
  obtain ⟨Φ₂, Φ'', h₂, h'', ⟨e'⟩⟩ := KhovanovStudies.WebsterDiagram.factors_of_isDiagramFunctor h'
  obtain ⟨Φ₃, Φ₄, h₃, h₄, ⟨e''⟩⟩ := KhovanovStudies.WebsterDiagram.factors_of_isDiagramFunctor h''
  obtain ⟨e₄⟩ := KhovanovStudies.WebsterDiagram.factors_of_isDiagramFunctor h₄
  have key := cohomology_crossedCup hl h₁ h₂ h₃ (emptyTriple _)
  obtain ⟨u⟩ := nonempty_unitObject_iso_unitObj (C := C) (Q := Q) (D := D)
    (labels C [i] (r ∘ gapSkip (0 : Fin 1)))
  have g := (Pi.eval _ (0 : Multiset I)).mapIso (Φ.mapIso u ≪≫
    (e ≪≫ Functor.isoWhiskerLeft Φ₁ (e' ≪≫ Functor.isoWhiskerLeft Φ₂ (e'' ≪≫
      Functor.isoWhiskerLeft Φ₃ e₄ ≪≫ Φ₃.rightUnitor))).app (unitObj C Q D _))
  have f (p j : ℤ) := (nonempty_linkHomology_iso C [i] Q D _ hΦ p j).some ≪≫
    (cohomology C Q D _ (emptyTriple _) p j).mapIso g
  exact ⟨fun hz => key.1 (hz.of_iso (f 0 0).symm), fun p hp j => (key.2 p hp j).of_iso (f p j)⟩

end CrossedUnknot

/-- Example. For one letter and the colour `1` the diagram with a crossing has a functor, and the
homology is the cohomology of its value on the ground field. -/
theorem exists_linkHomology_crossedUnknot_iso {I : Type u} [Fintype I] [DecidableEq I]
    [Subsingleton I] (C : CartanDatum I) {k : Type u} [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D] [Fact (IsParameterPolynomials C Q)]
    (i : I) {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 1) (h) :
    ∃ Φ, IsDiagramFunctor C D Q [i] (crossedUnknot r h) Φ ∧
      ∀ p j : ℤ, Nonempty ((linkHomology C [i] Q D (crossedUnknot r h)).obj ⟨p, j⟩ ≅
        (cohomology C Q D _ (emptyTriple _) p j).obj (Φ.obj (unitObject C Q D _) 0)) := by
  have hl := KhovanovStudies.WebsterDiagram.labels_fundamental C i hr
  obtain ⟨Φ, hΦ⟩ := exists_isDiagramFunctor_crossedUnknot (C := C) (Q := Q) (D := D) (w := [i]) h
    (WebsterBraidingSanity.exists_isPositiveCrossing_omega C D Q (by
      rw [hl]
      intro m j
      fin_cases m <;> rfl))
    (KhovanovStudies.WebsterDiagram.exists_isCap_fundamentalEnds C D Q i
      (KhovanovStudies.WebsterDiagram.labels_fundamental C i fun a => hr _))
  exact ⟨Φ, hΦ, nonempty_linkHomology_iso C [i] Q D _ hΦ⟩

/-- Value. For one letter and the colour `1` the homology of the unknot drawn with one positive
crossing is one-dimensional in two bidegrees, two homological degrees apart, and zero in the
others. -/
theorem finrank_linkHomology_crossedUnknot {I : Type u} [Fintype I] [DecidableEq I]
    [Subsingleton I] (C : CartanDatum I) {k : Type u} [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D] [Fact (IsParameterPolynomials C Q)]
    (i : I) {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 1) (h) (p j : ℤ) :
    Module.finrank k ((linkHomology C [i] Q D (crossedUnknot r h)).obj ⟨p, j⟩) =
      if p = 0 ∧ j = D * C.d i - redPair (l := 2) C D (fun _ _ => 1) 0 1 ∨
        p = -2 ∧ j = 3 * (D * C.d i) - redPair (l := 2) C D (fun _ _ => 1) 0 1 then 1 else 0 := by
  obtain ⟨Φ, hΦ, f⟩ := exists_linkHomology_crossedUnknot_iso C Q D i hr h
  obtain ⟨Φ₁, Φ', h₁, h', ⟨e⟩⟩ := KhovanovStudies.WebsterDiagram.factors_of_isDiagramFunctor hΦ
  obtain ⟨Φ₂, Φ'', h₂, h'', ⟨e'⟩⟩ := KhovanovStudies.WebsterDiagram.factors_of_isDiagramFunctor h'
  obtain ⟨Φ₃, Φ₄, h₃, h₄, ⟨e''⟩⟩ := KhovanovStudies.WebsterDiagram.factors_of_isDiagramFunctor h''
  obtain ⟨e₄⟩ := KhovanovStudies.WebsterDiagram.factors_of_isDiagramFunctor h₄
  obtain ⟨u⟩ := nonempty_unitObject_iso_unitObj (C := C) (Q := Q) (D := D)
    (labels C [i] (r ∘ gapSkip (0 : Fin 1)))
  have g := (Pi.eval _ (0 : Multiset I)).mapIso (Φ.mapIso u ≪≫
    (e ≪≫ Functor.isoWhiskerLeft Φ₁ (e' ≪≫ Functor.isoWhiskerLeft Φ₂ (e'' ≪≫
      Functor.isoWhiskerLeft Φ₃ e₄ ≪≫ Φ₃.rightUnitor))).app (unitObj C Q D _))
  refine (((f p j).some ≪≫ (cohomology C Q D _ (emptyTriple _) p j).mapIso
    g).toLinearEquiv.finrank_eq).trans ((FurtherNotions.Webster.finrank_cohomology_cup_crossing_cap
      C D Q i (KhovanovStudies.WebsterDiagram.labels_fundamental C i hr) h₁ h₂ h₃ _ p j).trans ?_)
  have hl : fundamentalEnds (I := I) = fun _ _ => 1 := by
    funext a x
    fin_cases a <;> rfl
  have hd : FurtherNotions.Webster.lineDegree C D i =
      D * C.d i - redPair (l := 2) C D (fun _ _ => 1) 0 1 := by
    rw [FurtherNotions.Webster.lineDegree, hl]
    rfl
  rw [hd]
  exact if_congr (by constructor <;> omega) rfl rfl

/-- Value. For `𝔰𝔩₂`, with degrees in units of `1 / 2`, the homology of the unknot of the colour `1`
drawn with one positive crossing is one-dimensional in the bidegrees `(0, 1)` and `(-2, 5)` and zero
in the others. -/
theorem finrank_linkHomology_crossedUnknot_sl2 {k : Type} [Field k]
    (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] {r : Fin 2 → (Fin 1 → ℕ) × Bool}
    (hr : ∀ a, (r a).1 = fun _ => 1) (h) (p j : ℤ) :
    Module.finrank k ((linkHomology (CartanDatum.typeA 1) [0] Q 2 (crossedUnknot r h)).obj ⟨p, j⟩) =
      if p = 0 ∧ j = 1 ∨ p = -2 ∧ j = 5 then 1 else 0 := by
  have h1 : redPair (CartanDatum.typeA 1) 2 (fun _ _ => 1 : Fin 2 → Fin 1 → ℕ) 0 1 = 1 := by decide
  rw [finrank_linkHomology_crossedUnknot _ Q 2 0 hr h p j, h1]
  rfl

end FoamCat.WebsterDecategorificationSanity

end
