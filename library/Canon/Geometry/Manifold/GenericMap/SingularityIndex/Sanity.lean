import Canon.Geometry.Manifold.GenericMap.SingularityIndex
import Canon.Geometry.Manifold.GenericMap.Singularity
import Canon.Geometry.Manifold.GenericMap.Graphic
import Canon.Lemmas.ComplementaryLemmas.GenericMap.IndexUnique
import Canon.Lemmas.Geometry.Manifold.FoldNormalForm
import Canon.Lemmas.Manifold.SingularityCodimension
import Canon.Lemmas.Manifold.SwallowtailCoordinates
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Tests for the index of a singularity

* There are four types for maps of a surface and eight for maps of a surface times an interval, with
  0, 2, 2, 4 and 0, 2, 4, 8, 4, 2, 4, 4 indices, the local diffeomorphism alone having none. In
  dimension three the changes of coordinates of the target and the normal forms agree with those of
  `GenericMap.SingularityType`.
* The local rings of the types are `ℝ[x]/(x ^ m)` with `m = 2` for the folds and the 2D Morse
  singularities and relation, `3` for the cusps, cusp inversion and cusp flip, and `4` for the
  swallowtail. The codimensions are `0`, `1`, `2`, `2` for a surface and `0`, `1`, `2`, `2`, `3`,
  `3`, `3`, `3` for a surface times an interval.
* Every normal form has its own type and index at the origin, and the origin goes to the origin.
* At an interior point a map that is continuous there has at most one index of each type.
* The fold of the plane with any smooth curve of critical values has the index of its sign and
  not the other one, and so does the fold in dimension three.
* A swallowtail in normal form has the index of its signs and no other one. A map that is a
  swallowtail in any smooth coordinates, in general position with respect to the projections, has an
  index, also where coordinates compatible with the projections do not bring it to a normal form.
* A fold may be met at an interior or a boundary point of a surface times an interval.
* The identity has no index of any type, the degenerate map `(x₀⁶, x₁)` has no fold index, and a
  fold along the fibres of the projection in the wrong direction is no fold.
-/

namespace GenericMap.SingularityIndexSanity

open Filter Set Manifold
open scoped Manifold ContDiff Topology

/-- The identity is a change of coordinates of the target. -/
theorem isTriangularChartAt_id {n : ℕ} (b : Fin n → ℝ) : IsTriangularChartAt id b :=
  ⟨⟨univ, univ_mem, contDiffOn_id⟩, ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivAt_id b⟩,
    fun i _ _ h => h i le_rfl, fun i => by rw [fderiv_id]; simp⟩

/-- In dimension three the changes of coordinates are the flag charts of `ℝ² × I`. -/
theorem isTriangularChartAt_iff_isFlagChartAt (ψ : (Fin 3 → ℝ) → Fin 3 → ℝ) (b : Fin 3 → ℝ) :
    IsTriangularChartAt ψ b ↔ IsFlagChartAt ψ b := by
  constructor
  · rintro ⟨hc, hd, h, hp⟩
    refine ⟨hc, hd, fun y y' h2 => h 2 y y' ?_, fun y y' h1 h2 => h 1 y y' ?_, hp⟩
    · intro j hj; fin_cases j <;> simp_all
    · intro j hj; fin_cases j <;> simp_all
  · intro h
    refine ⟨h.contDiffOn, h.hasFDerivAt, fun i y y' hj => ?_, h.pos⟩
    fin_cases i
    · rw [show y = y' from funext fun j => hj j (Fin.zero_le j)]
    · exact h.comp_one y y' (hj 1 (by decide)) (hj 2 (by decide))
    · exact h.comp_two y y' (hj 2 (by decide))

/-- The shear `(y₀, y₁ + y₀)` does not cover the projection of the plane to the line, although
its diagonal partials are `1`. -/
theorem not_isTriangularChartAt_planeShear :
    ¬ IsTriangularChartAt (fun y : Fin 2 → ℝ => ![y 0, y 1 + y 0]) 0 := by
  intro h
  have h1 := h.2.2.1 1 ![1, 0] 0 (by intro j hj; fin_cases j <;> simp_all)
  simp at h1

/-- There are four types for a surface, eight for a surface times an interval, and none in any
other dimension. -/
theorem kinds :
    (∀ k : SingularityKind 2, k = .localDiffeo₂ ∨ k = .fold₂ ∨ k = .cusp₂ ∨ k = .morse₂) ∧
    (∀ k : SingularityKind 3, k = .localDiffeo ∨ k = .fold ∨ k = .morse2D ∨ k = .morse2DRelation ∨
      k = .cuspInversion ∨ k = .cusp ∨ k = .cuspFlip ∨ k = .swallowtail) ∧
    ∀ n, n ≠ 2 → n ≠ 3 → IsEmpty (SingularityKind n) := by
  refine ⟨fun k => ?_, fun k => ?_, fun n h2 h3 => ⟨fun k => ?_⟩⟩
  · cases k <;> simp
  · cases k <;> simp
  · cases k <;> simp_all

/-- There are four types for a surface and eight for a surface times an interval. -/
theorem card_kinds : Nat.card (SingularityKind 2) = 4 ∧ Nat.card (SingularityKind 3) = 8 := by
  let f : Fin 4 → SingularityKind 2 := ![.localDiffeo₂, .fold₂, .cusp₂, .morse₂]
  let g : Fin 8 → SingularityKind 3 := ![.localDiffeo, .fold, .morse2D, .morse2DRelation,
    .cuspInversion, .cusp, .cuspFlip, .swallowtail]
  have hf : f.Bijective := by
    refine ⟨fun i j h => ?_, fun k => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | rfl | cases h
    · cases k
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hg : g.Bijective := by
    refine ⟨fun i j h => ?_, fun k => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | rfl | cases h
    · cases k
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
  simp [← Nat.card_eq_of_bijective f hf, ← Nat.card_eq_of_bijective g hg]

/-- The numbers of indices of the twelve types, for a surface and for a surface times an
interval. -/
theorem card_index :
    Nat.card SingularityKind.localDiffeo₂.Index = 0 ∧
    Nat.card SingularityKind.localDiffeo.Index = 0 ∧
    Nat.card SingularityKind.fold₂.Index = 2 ∧ Nat.card SingularityKind.cusp₂.Index = 2 ∧
    Nat.card SingularityKind.morse₂.Index = 4 ∧ Nat.card SingularityKind.fold.Index = 2 ∧
    Nat.card SingularityKind.morse2D.Index = 4 ∧
    Nat.card SingularityKind.morse2DRelation.Index = 8 ∧
    Nat.card SingularityKind.cuspInversion.Index = 4 ∧ Nat.card SingularityKind.cusp.Index = 2 ∧
    Nat.card SingularityKind.cuspFlip.Index = 4 ∧
    Nat.card SingularityKind.swallowtail.Index = 4 := by
  simp [SingularityKind.Index]

/-- The local diffeomorphism is the only type without an index. -/
theorem isEmpty_index_iff :
    (∀ k : SingularityKind 2, IsEmpty k.Index ↔ k = .localDiffeo₂) ∧
    ∀ k : SingularityKind 3, IsEmpty k.Index ↔ k = .localDiffeo := by
  have he : IsEmpty Empty := inferInstance
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> cases k <;> simp [SingularityKind.Index, he]

/-- The normal forms of the six named three-dimensional types are those of the named
`GenericMap.SingularityType`s. -/
theorem normalForm_eq_singularityType :
    SingularityKind.fold.normalForm = SingularityType.fold.normalForm ∧
    SingularityKind.morse2D.normalForm = SingularityType.morse2D.normalForm ∧
    SingularityKind.morse2DRelation.normalForm = SingularityType.morse2DRelation.normalForm ∧
    SingularityKind.cuspInversion.normalForm = SingularityType.cuspInversion.normalForm ∧
    SingularityKind.cusp.normalForm = SingularityType.cusp.normalForm ∧
    SingularityKind.cuspFlip.normalForm = SingularityType.cuspFlip.normalForm :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The swallowtail is the last type of isolated singularity of a graphic in `ℝ² × I`. -/
theorem normalForm_swallowtail (ε : ℤˣ × ℤˣ) :
    SingularityKind.swallowtail.normalForm ε = (Graphic3D.pointType 3).normalForm ε :=
  rfl

/-- The fold, the cusp and the 2D Morse singularity in dimension three are those of the plane,
constant along the interval. -/
theorem normalForm_suspend (ε : ℤˣ) (δ : ℤˣ × ℤˣ) (x : Fin 3 → ℝ) :
    SingularityKind.fold.normalForm ε x =
        Fin.snoc (α := fun _ => ℝ)
          (SingularityKind.fold₂.normalForm ε ![x 0, x 1]) (x 2) ∧
    SingularityKind.cusp.normalForm ε x =
        Fin.snoc (α := fun _ => ℝ)
          (SingularityKind.cusp₂.normalForm ε ![x 0, x 1]) (x 2) ∧
    SingularityKind.morse2D.normalForm δ x =
        Fin.snoc (α := fun _ => ℝ)
          (SingularityKind.morse₂.normalForm δ ![x 0, x 1]) (x 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;>
    simp [SingularityKind.normalForm, Fin.snoc]

/-- Normal forms send the origin to the origin. -/
theorem normalForm_zero {n : ℕ} (k : SingularityKind n) (i : k.Index) : k.normalForm i 0 = 0 := by
  cases k
  case localDiffeo₂ | localDiffeo => exact Empty.elim i
  all_goals ext j <;> fin_cases j <;> simp [SingularityKind.normalForm]

section LocalRing

open MvPolynomial

/-- The map `f` is polynomial, and modulo its components the polynomials form the algebra
`ℝ[x]/(x ^ m)`: this is the local ring of `f` at the origin. -/
def HasLocalRing {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (m : ℕ) : Prop :=
  ∃ P : Fin n → MvPolynomial (Fin n) ℝ, (∀ x j, f x j = eval x (P j)) ∧
    Nonempty ((MvPolynomial (Fin n) ℝ ⧸ Ideal.span (Set.range P)) ≃ₐ[ℝ]
      Polynomial ℝ ⧸ Ideal.span {(Polynomial.X : Polynomial ℝ) ^ m})

/-- A map with the component `p` at `c` and the coordinates as other components has the local ring
`ℝ[x]/(x ^ m)` when `p` and `X c ^ m` agree, up to a factor, modulo the other coordinates. -/
theorem hasLocalRing_of {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} (c : Fin n) (m : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (a : Fin n → MvPolynomial (Fin n) ℝ)
    (hf : ∀ x j, f x j = eval x (Function.update X c p j))
    (h0 : Polynomial.X ^ m ∣ aeval (Pi.single c (Polynomial.X : Polynomial ℝ)) p)
    (ha : ∑ j, a j * Function.update X c p j = X c ^ m) : HasLocalRing f m := by
  let I := Ideal.span (Set.range (Function.update X c p))
  let J := Ideal.span {(Polynomial.X : Polynomial ℝ) ^ m}
  have hI : I ≤ J.comap (aeval (Pi.single c (Polynomial.X : Polynomial ℝ))).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    obtain rfl | hj := eq_or_ne j c
    · simpa using Ideal.mem_span_singleton.2 h0
    · simp [hj]
  have hJ : J ≤ I.comap (Polynomial.aeval (X c : MvPolynomial (Fin n) ℝ)).toRingHom := by
    refine Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_)
    simpa using (Ideal.mem_span_range_iff_exists_fun.2 ⟨a, ha⟩ : X c ^ m ∈ I)
  let f : (MvPolynomial (Fin n) ℝ ⧸ I) →ₐ[ℝ] Polynomial ℝ ⧸ J := Ideal.quotientMapₐ J _ hI
  let g : (Polynomial ℝ ⧸ J) →ₐ[ℝ] MvPolynomial (Fin n) ℝ ⧸ I := Ideal.quotientMapₐ I _ hJ
  refine ⟨_, hf, ⟨AlgEquiv.ofAlgHom f g (Ideal.Quotient.algHom_ext _ (Polynomial.algHom_ext ?_))
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun j => ?_))⟩⟩
  · show Ideal.Quotient.mk J (aeval _ (Polynomial.aeval (X c) Polynomial.X)) = _
    rw [Polynomial.aeval_X, aeval_X, Pi.single_eq_same]
    rfl
  · show Ideal.Quotient.mk I (Polynomial.aeval (X c) (aeval _ (X j))) = Ideal.Quotient.mk I (X j)
    rw [aeval_X]
    obtain rfl | hj := eq_or_ne j c
    · rw [Pi.single_eq_same, Polynomial.aeval_X]
    · have : X j ∈ I := Ideal.subset_span ⟨j, Function.update_of_ne hj _ _⟩
      rw [Pi.single_eq_of_ne hj, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem.2 this]

/-- The constant polynomial of a sign. -/
noncomputable def sgn {n : ℕ} (ε : ℤˣ) : MvPolynomial (Fin n) ℝ := C ((ε : ℤ) : ℝ)

theorem sgn_eq {n : ℕ} (ε : ℤˣ) :
    (sgn ε : MvPolynomial (Fin n) ℝ) = 1 ∨ (sgn ε : MvPolynomial (Fin n) ℝ) = -1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [sgn]

/-- The exponent `m` of the local ring `ℝ[x]/(x ^ m)` of a type. -/
def localDegree : {n : ℕ} → SingularityKind n → ℕ
  | _, .localDiffeo₂ | _, .localDiffeo => 1
  | _, .fold₂ | _, .fold | _, .morse₂ | _, .morse2D | _, .morse2DRelation => 2
  | _, .cusp₂ | _, .cusp | _, .cuspInversion | _, .cuspFlip => 3
  | _, .swallowtail => 4

/-- **The local rings** of the singularity types. -/
theorem hasLocalRing_normalForm {n : ℕ} (k : SingularityKind n) (i : k.Index) :
    HasLocalRing (k.normalForm i) (localDegree k) := by
  cases k
  case localDiffeo₂ | localDiffeo => exact Empty.elim i
  case' fold₂ => refine hasLocalRing_of 0 2 (sgn i * X 0 ^ 2) ![sgn i, 0] ?_ ?_ ?_
  case' fold => refine hasLocalRing_of 0 2 (sgn i * X 0 ^ 2) ![sgn i, 0, 0] ?_ ?_ ?_
  case' cusp₂ =>
    refine hasLocalRing_of 0 3 (X 0 ^ 3 + sgn i * X 0 * X 1) ![1, -sgn i * X 0] ?_ ?_ ?_
  case' cusp =>
    refine hasLocalRing_of 0 3 (X 0 ^ 3 + sgn i * X 0 * X 1) ![1, -sgn i * X 0, 0] ?_ ?_ ?_
  case' morse₂ =>
    refine hasLocalRing_of 1 2 (sgn i.1 * X 0 ^ 2 + sgn i.2 * X 1 ^ 2)
      ![-sgn i.2 * sgn i.1 * X 0, sgn i.2] ?_ ?_ ?_
  case' morse2D =>
    refine hasLocalRing_of 1 2 (sgn i.1 * X 0 ^ 2 + sgn i.2 * X 1 ^ 2)
      ![-sgn i.2 * sgn i.1 * X 0, sgn i.2, 0] ?_ ?_ ?_
  case' morse2DRelation =>
    refine hasLocalRing_of 1 2 (sgn i.1 * X 1 ^ 2 + sgn i.2.1 * X 0 * X 2 + sgn i.2.2 * X 0 ^ 3)
      ![-sgn i.1 * (sgn i.2.1 * X 2 + sgn i.2.2 * X 0 ^ 2), sgn i.1, 0] ?_ ?_ ?_
  case' cuspInversion =>
    refine hasLocalRing_of 0 3 (X 0 ^ 3 + sgn i.1 * X 2 * X 0 + sgn i.2 * X 1 ^ 2 * X 0)
      ![1, -sgn i.2 * X 1 * X 0, -sgn i.1 * X 0] ?_ ?_ ?_
  case' cuspFlip =>
    refine hasLocalRing_of 1 3 (X 1 ^ 3 + sgn i.1 * X 1 * X 0 + sgn i.2 * X 1 ^ 2 * X 2)
      ![-sgn i.1 * X 1, 1, -sgn i.2 * X 1 ^ 2] ?_ ?_ ?_
  case' swallowtail =>
    refine hasLocalRing_of 0 4 (sgn i.1 * X 0 ^ 4 + X 1 * X 0 + sgn i.2 * X 2 * X 0 ^ 2)
      ![sgn i.1, -sgn i.1 * X 0, -sgn i.1 * sgn i.2 * X 0 ^ 2] ?_ ?_ ?_
  all_goals first
    | exact fun x j => by fin_cases j <;> simp [SingularityKind.normalForm, sgn]
    | (simp; done)
    | simp [Fin.sum_univ_succ] <;> ring_nf <;> simp <;> exact sgn_eq _

end LocalRing

/-- **The codimensions** of the singularity types. -/
theorem codim_kinds :
    SingularityKind.localDiffeo₂.codim = 0 ∧ SingularityKind.fold₂.codim = 1 ∧
    SingularityKind.cusp₂.codim = 2 ∧ SingularityKind.morse₂.codim = 2 ∧
    SingularityKind.localDiffeo.codim = 0 ∧ SingularityKind.fold.codim = 1 ∧
    SingularityKind.morse2D.codim = 2 ∧ SingularityKind.cusp.codim = 2 ∧
    SingularityKind.morse2DRelation.codim = 3 ∧ SingularityKind.cuspInversion.codim = 3 ∧
    SingularityKind.cuspFlip.codim = 3 ∧ SingularityKind.swallowtail.codim = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The points at which a normal form has a singularity of its own type form the linear subspace on
which as many coordinates vanish as the codimension of the type says. -/
theorem exists_hasIndexAt_normalForm_iff {n : ℕ} (k : SingularityKind n) (i : k.Index)
    (p : Fin n → ℝ) :
    (∃ i', HasIndexAt 𝓘(ℝ, Fin n → ℝ) k i' (k.normalForm i) p) ↔
      ∀ j : Fin n, (j : ℕ) < k.codim → p j = 0 :=
  GenericMap.exists_hasIndexAt_normalForm_iff k i p

/-- Coordinates of the target in which a map takes a normal form near a point send its value
there to the origin. -/
theorem apply_value_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] {n : ℕ} {k : SingularityKind n} {i : k.Index} {f : M → Fin n → ℝ}
    {ψ : (Fin n → ℝ) → Fin n → ℝ} {e : E ≃L[ℝ] (Fin n → ℝ)} {g : M → E} {p : M}
    (h : ∀ᶠ x in 𝓝 p, ψ (f x) = k.normalForm i (e (g x - g p))) : ψ (f p) = 0 :=
  h.self_of_nhds.trans (by rw [sub_self, map_zero]; exact normalForm_zero k i)

/-- The coordinates of the target of a singularity with an index are centred at its value. -/
theorem HasIndexAt.exists_centred {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} {k : SingularityKind n} {i : k.Index}
    {f : M → Fin n → ℝ} {p : M} (h : HasIndexAt I k i f p) :
    ∃ ψ, ComplementaryLemmas.IsTargetChartAt k ψ (f p) ∧ ψ (f p) = 0 := by
  obtain ⟨φ, -, -, e, ψ, hψ, h⟩ := h
  exact ⟨ψ, hψ, apply_value_eq_zero h⟩

/-- Each normal form has its type and its index at the origin: every type occurs. -/
theorem hasIndexAt_normalForm {n : ℕ} (k : SingularityKind n) (i : k.Index) :
    HasIndexAt 𝓘(ℝ, Fin n → ℝ) k i (k.normalForm i) 0 := by
  refine ⟨OpenPartialHomeomorph.refl _, refl_mem_maximalAtlas ∞, mem_univ _,
    ContinuousLinearEquiv.refl ℝ _, id,
    ComplementaryLemmas.isTargetChartAt_of_isTriangularChartAt k (isTriangularChartAt_id _),
    Eventually.of_forall fun x => ?_⟩
  simp

/-- **The index is well defined**: at an interior point of the source, a map that is continuous
there has at most one index of each type, whatever the coordinates in which it is read. -/
theorem hasIndexAt_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {k : SingularityKind n} {i i' : k.Index}
    {f : M → Fin n → ℝ} {p : M} (hp : I.IsInteriorPoint p) (hf : ContinuousAt f p)
    (h : HasIndexAt I k i f p) (h' : HasIndexAt I k i' f p) : i = i' :=
  ComplementaryLemmas.SingularityIndex.index_unique hp hf h h'

section Axis

variable {n : ℕ} {ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℝ}

/-- On the fibre of the first projection through `b` the components after the first are
constant. -/
theorem apply_add_single_succ (hψ : IsTriangularChartAt ψ b) (r : ℝ) (j : Fin n) :
    ψ (b + Pi.single 0 r) j.succ = ψ b j.succ := by
  refine hψ.2.2.1 _ _ _ fun l hl => ?_
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact Fin.succ_ne_zero j (le_antisymm hl (Fin.zero_le _))
  simp [hl0]

/-- On the fibre of the first projection through `b` the first component has a positive
derivative at `b`. -/
theorem hasDerivAt_apply_add_single (hψ : IsTriangularChartAt ψ b) :
    HasDerivAt (fun r : ℝ => ψ (b + Pi.single 0 r) 0) (fderiv ℝ ψ b (Pi.single 0 1) 0) 0 := by
  obtain ⟨e, he⟩ := hψ.2.1
  have hl : HasDerivAt (fun r : ℝ => b + Pi.single 0 r) (Pi.single 0 1) 0 := by
    have h := (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ))
      (Pi.single (0 : Fin (n + 1)) (1 : ℝ))).const_add b
    simpa [← Pi.single_smul] using h
  have hb : b = b + Pi.single 0 (0 : ℝ) := by simp
  rw [he.fderiv]
  exact hasDerivAt_pi.1 ((hb ▸ he).comp_hasDerivAt (0 : ℝ) hl) 0

/-- On the fibre of the first projection through `b` the first component increases through its
value at `b`. -/
theorem eventually_pos_mul_sub (hψ : IsTriangularChartAt ψ b) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), 0 < r * (ψ (b + Pi.single 0 r) 0 - ψ b 0) := by
  have h := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_apply_add_single hψ)
  filter_upwards [h.eventually (lt_mem_nhds (hψ.2.2.2 0)), self_mem_nhdsWithin] with r hr hr0
  have hr0 : r ≠ 0 := hr0
  rw [slope_def_field] at hr
  simp only [Pi.single_zero, add_zero, sub_zero] at hr
  have h2 : (0 : ℝ) < r ^ 2 := by positivity
  have := mul_pos h2 hr
  calc (0 : ℝ) < r ^ 2 * ((ψ (b + Pi.single 0 r) 0 - ψ b 0) / r) := this
    _ = r * (ψ (b + Pi.single 0 r) 0 - ψ b 0) := by field_simp

/-- A map that is `ε t²` along a curve in the fibre of the first projection through its value
cannot take, along that curve, the values `(ε' s², 0, …, 0)` in other admissible coordinates
unless `ε' = ε`. -/
theorem sign_eq {ε ε' : ℤˣ} (hψ : IsTriangularChartAt ψ b) (hb : ψ b 0 = 0) {s : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ),
      ψ (b + (Pi.single 0 (((ε : ℤ) : ℝ) * t ^ 2) : Fin (n + 1) → ℝ)) 0 =
        (((ε' : ℤ) : ℝ) * s t ^ 2 : ℝ)) :
    ε' = ε := by
  have hε : ((ε : ℤ) : ℝ) = 1 ∨ ((ε : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hc : Tendsto (fun t : ℝ => ((ε : ℤ) : ℝ) * t ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.mul (continuous_pow 2)).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : t ≠ 0 := ht
      rcases hε with h | h <;> simp [h, ht]
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((hc.eventually (eventually_pos_mul_sub hψ)).and
    (h.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin |>.exists
  rw [h2, hb, sub_zero] at h1
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · rfl
  · simp at h1; nlinarith [sq_nonneg t, sq_nonneg (s t)]
  · simp at h1; nlinarith [sq_nonneg t, sq_nonneg (s t)]
  · rfl

end Axis

/-- The coordinates `(y₀ - γ(y₁), y₁)` of the plane straighten the curve `y₀ = γ(y₁)`. -/
theorem isTriangularChartAt_sub_graph {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (b : Fin 2 → ℝ) :
    IsTriangularChartAt (fun y => ![y 0 - γ (y 1), y 1]) b := by
  set c := deriv γ (b 1)
  let D : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![v 0 - c * v 1, v 1]
      invFun := fun v => ![v 0 + c * v 1, v 1]
      map_add' := fun v w => by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun a v => by ext j; fin_cases j <;> simp <;> ring
      left_inv := fun v => by ext j; fin_cases j <;> simp
      right_inv := fun v => by ext j; fin_cases j <;> simp }
  have dγ : HasDerivAt γ c (b 1) := (hγ.differentiable (by simp) _).hasDerivAt
  have hψ : HasFDerivAt (fun y : Fin 2 → ℝ => ![y 0 - γ (y 1), y 1]) (D : _ →L[ℝ] _) b := by
    refine hasFDerivAt_pi'.2 fun j => ?_
    fin_cases j
    · exact ((hasFDerivAt_apply (𝕜 := ℝ) 0 b).sub (dγ.comp_hasFDerivAt b
        (hasFDerivAt_apply (𝕜 := ℝ) 1 b))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [D])
    · exact (hasFDerivAt_apply (𝕜 := ℝ) 1 b).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [D])
  refine ⟨⟨univ, univ_mem, (contDiff_pi.2 fun j => ?_).contDiffOn⟩, ⟨D, hψ⟩, fun j y y' h => ?_,
    fun j => ?_⟩
  · fin_cases j
    · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).sub (hγ.comp (contDiff_apply ℝ ℝ (1 : Fin 2)))
    · exact contDiff_apply ℝ ℝ (1 : Fin 2)
  · fin_cases j
    · simp [h 0 le_rfl, h 1 (by decide)]
    · simp [h 1 le_rfl]
  · rw [hψ.fderiv]
    fin_cases j <;> simp [D]

/-- The fold `(ε x₀² + γ(x₁), x₁)` of the plane along any smooth curve of critical values has at
the origin the fold index `ε`, and not the other one. -/
theorem hasIndexAt_fold₂_graph_iff {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (ε ε' : ℤˣ) :
    HasIndexAt 𝓘(ℝ, Fin 2 → ℝ) SingularityKind.fold₂ ε'
      (fun x : Fin 2 → ℝ => ![((ε : ℤ) : ℝ) * x 0 ^ 2 + γ (x 1), x 1]) 0 ↔ ε' = ε := by
  constructor
  · rintro ⟨φ, -, -, e, ψ, hψ, h⟩
    set f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![((ε : ℤ) : ℝ) * x 0 ^ 2 + γ (x 1), x 1]
    have h0 := apply_value_eq_zero h
    have hc : Tendsto (fun t : ℝ => (Pi.single 0 t : Fin 2 → ℝ)) (𝓝 0) (𝓝 0) :=
      (continuous_single (A := fun _ : Fin 2 => ℝ) 0).tendsto' 0 0 (Pi.single_zero 0)
    refine sign_eq hψ (congrFun h0 0)
      (s := fun t => e (φ.extend 𝓘(ℝ, Fin 2 → ℝ) (Pi.single 0 t) - φ.extend 𝓘(ℝ, Fin 2 → ℝ) 0) 0) ?_
    filter_upwards [hc.eventually h] with t ht
    have hf : f (Pi.single 0 t) = f 0 + Pi.single 0 (((ε : ℤ) : ℝ) * t ^ 2) := by
      ext j; fin_cases j <;> simp [f] <;> ring
    rw [← hf, ht]
    simp [SingularityKind.normalForm]
  · rintro rfl
    refine ⟨OpenPartialHomeomorph.refl _, refl_mem_maximalAtlas ∞, mem_univ _,
      ContinuousLinearEquiv.refl ℝ _, _, isTriangularChartAt_sub_graph hγ _,
      Eventually.of_forall fun x => ?_⟩
    ext j; fin_cases j <;> simp [SingularityKind.normalForm]

/-- The fold in dimension three has at the origin the index of its sign, and not the other
one. -/
theorem hasIndexAt_fold_iff (ε ε' : ℤˣ) :
    HasIndexAt 𝓘(ℝ, Fin 3 → ℝ) SingularityKind.fold ε'
      (SingularityKind.fold.normalForm ε) 0 ↔ ε' = ε := by
  constructor
  · rintro ⟨φ, -, -, e, ψ, hψ, h⟩
    have h0 := apply_value_eq_zero h
    have hc : Tendsto (fun t : ℝ => (Pi.single 0 t : Fin 3 → ℝ)) (𝓝 0) (𝓝 0) :=
      (continuous_single (A := fun _ : Fin 3 => ℝ) 0).tendsto' 0 0 (Pi.single_zero 0)
    refine sign_eq hψ (congrFun h0 0)
      (s := fun t => e (φ.extend 𝓘(ℝ, Fin 3 → ℝ) (Pi.single 0 t) - φ.extend 𝓘(ℝ, Fin 3 → ℝ) 0) 0) ?_
    filter_upwards [hc.eventually h] with t ht
    have hf : SingularityKind.fold.normalForm ε (Pi.single 0 t) =
        SingularityKind.fold.normalForm ε 0 + Pi.single 0 (((ε : ℤ) : ℝ) * t ^ 2) := by
      ext j; fin_cases j <;> simp [SingularityKind.normalForm]
    rw [← hf, ht]
    simp [SingularityKind.normalForm]
  · rintro rfl
    exact hasIndexAt_normalForm _ _

/-- A degenerate map: `(x₀⁶, x₁)` is the square of the first coordinate in continuous, not
smooth, coordinates, and has no fold index at the origin. -/
theorem not_hasIndexAt_fold₂_sextic (ε : ℤˣ) :
    ¬ HasIndexAt 𝓘(ℝ, Fin 2 → ℝ) SingularityKind.fold₂ ε
      (fun x : Fin 2 → ℝ => ![x 0 ^ 6, x 1]) 0 := by
  rintro ⟨φ, hφ, hp, e, ψ, hψ, h⟩
  set f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![x 0 ^ 6, x 1]
  set g := fun r : ℝ => ψ (f 0 + Pi.single 0 r) 0
  have h0 := apply_value_eq_zero h
  obtain ⟨C, hC⟩ := exists_norm_sub_le_of_mem_maximalAtlas hφ hp
  obtain ⟨K, hK⟩ := (hasDerivAt_apply_add_single hψ).isBigO_sub.bound
  set A := ‖(e.symm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))‖
  have hc : Tendsto (fun t : ℝ => (Pi.single 0 t : Fin 2 → ℝ)) (𝓝 0) (𝓝 0) :=
    (continuous_single (A := fun _ : Fin 2 => ℝ) 0).tendsto' 0 0 (Pi.single_zero 0)
  have h6 : Tendsto (fun t : ℝ => t ^ 6) (𝓝 0) (𝓝 0) := (continuous_pow 6).tendsto' 0 0 (by simp)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), (C * A) ^ 2 * K * t ^ 4 < 1 :=
    (((continuous_const.mul (continuous_pow 4)).tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds one_pos))
  obtain ⟨t, ht, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ := exists_ne_zero_of_eventually_nhds_zero
    ((((hc.eventually h).and (hc.eventually hC)).and (h6.eventually hK)).and hsmall)
  set y := e (φ.extend 𝓘(ℝ, Fin 2 → ℝ) (Pi.single 0 t) - φ.extend 𝓘(ℝ, Fin 2 → ℝ) 0) with hy
  have hf : f (Pi.single 0 t) = f 0 + Pi.single 0 (t ^ 6) := by
    ext j; fin_cases j <;> simp [f]
  rw [hf] at h1
  have y1 : y 1 = 0 := by
    have hs : ψ (f 0 + Pi.single 0 (t ^ 6)) 1 = ψ (f 0) 1 := apply_add_single_succ hψ _ 0
    have := congrFun h1 1
    rw [hs, h0] at this
    simpa [SingularityKind.normalForm] using this.symm
  have y0 : |y 0| ^ 2 ≤ K * t ^ 6 := by
    have he : g (t ^ 6) = ((ε : ℤ) : ℝ) * y 0 ^ 2 :=
      (congrFun h1 0).trans (by simp [SingularityKind.normalForm])
    have h3 : ‖g (t ^ 6) - g 0‖ ≤ K * ‖t ^ 6 - 0‖ := h3
    have hg0 : g 0 = 0 := by simpa [g] using congrFun h0 0
    rw [he, hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ t ^ 6 by positivity)] at h3
    rw [sq_abs]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa [abs_of_nonneg (sq_nonneg (y 0))] using h3
  have hny : ‖y‖ ≤ |y 0| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => by
    fin_cases j <;> simp [y1]
  have hd : ‖φ (Pi.single 0 t) - φ 0‖ ≤ A * ‖y‖ := by
    have := (e.symm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).le_opNorm y
    simpa [A, hy] using this
  have hA : 0 ≤ A := norm_nonneg _
  have hx : ‖(Pi.single 0 t : Fin 2 → ℝ) - 0‖ = |t| := by
    rw [sub_zero, Pi.norm_single, Real.norm_eq_abs]
  rw [hx] at h2
  rcases le_or_gt C 0 with hC0 | hC0
  · exact ht (abs_nonpos_iff.1 (h2.trans (mul_nonpos_of_nonpos_of_nonneg hC0 (norm_nonneg _))))
  have h5 : |t| ≤ C * A * |y 0| := by
    calc |t| ≤ C * ‖φ (Pi.single 0 t) - φ 0‖ := h2
      _ ≤ C * (A * |y 0|) := by
          gcongr
          exact hd.trans (mul_le_mul_of_nonneg_left hny hA)
      _ = C * A * |y 0| := by ring
  have h7 : t ^ 2 ≤ (C * A) ^ 2 * (K * t ^ 6) := by
    calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      _ ≤ (C * A * |y 0|) ^ 2 := by gcongr
      _ = (C * A) ^ 2 * |y 0| ^ 2 := by ring
      _ ≤ (C * A) ^ 2 * (K * t ^ 6) := by gcongr
  have h8 : 0 < t ^ 2 := by positivity
  nlinarith

/-- Smooth coordinates of a normed space have at each point of their domain an injective
derivative. -/
theorem hasFDerivAt_coord {m : ℕ} {φ : OpenPartialHomeomorph (Fin m → ℝ) (Fin m → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin m → ℝ) ∞ (Fin m → ℝ)) {p : Fin m → ℝ}
    (hp : p ∈ φ.source) (e : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) :
    ∃ D : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ), Function.Surjective D ∧
      HasFDerivAt (fun x => e (φ.extend 𝓘(ℝ, Fin m → ℝ) x - φ.extend 𝓘(ℝ, Fin m → ℝ) p)) D p := by
  have h := IsManifold.compatible_of_mem_maximalAtlas hφ (refl_mem_maximalAtlas (E := Fin m → ℝ) ∞)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 : ContDiffOn ℝ ∞ φ.symm φ.target := by simpa [contDiffPregroupoid] using h.1
  have h2 : ContDiffOn ℝ ∞ φ φ.source := by simpa [contDiffPregroupoid] using h.2
  have d1 : DifferentiableAt ℝ φ.symm (φ p) :=
    (h1.contDiffAt (φ.open_target.mem_nhds (φ.map_source hp))).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ φ p :=
    (h2.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hid : (fderiv ℝ φ.symm (φ p)).comp (fderiv ℝ φ p) = ContinuousLinearMap.id ℝ _ := by
    refine (d1.hasFDerivAt.comp p d2.hasFDerivAt).unique
      ((hasFDerivAt_id p).congr_of_eventuallyEq ?_)
    filter_upwards [φ.open_source.mem_nhds hp] with x hx using φ.left_inv hx
  have hinj : Function.Injective (fderiv ℝ φ p) := fun v w hvw => by
    simpa [hvw] using (congrArg (fun L => L v) hid).symm.trans
      ((congrArg (fderiv ℝ φ.symm (φ p)) hvw).trans (congrArg (fun L => L w) hid))
  refine ⟨(e : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).comp (fderiv ℝ φ p),
    e.surjective.comp (LinearMap.surjective_of_injective hinj), ?_⟩
  exact e.hasFDerivAt.comp p (d2.hasFDerivAt.sub_const (φ p))

/-- Every normal form has a component whose derivative at the origin vanishes: the origin is a
critical point of it. -/
theorem exists_hasFDerivAt_zero {n : ℕ} (k : SingularityKind n) (i : k.Index) :
    ∃ j, HasFDerivAt (fun y => k.normalForm i y j) (0 : (Fin n → ℝ) →L[ℝ] ℝ) 0 := by
  have key : ∀ {m : ℕ} {g : (Fin m → ℝ) → ℝ}, ContDiff ℝ 1 g →
      (∀ v, deriv (fun t : ℝ => g (t • v)) 0 = 0) → HasFDerivAt g (0 : (Fin m → ℝ) →L[ℝ] ℝ) 0 := by
    intro m g hg hv
    have hd := (hg.differentiable one_ne_zero 0).hasFDerivAt
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v
    have hc := ((zero_smul ℝ v).symm ▸ hd).comp_hasDerivAt (0 : ℝ) hl
    have h := hc.deriv.symm.trans (hv v)
    rw [zero_smul] at h
    simpa using h
  cases k
  case localDiffeo₂ | localDiffeo => exact Empty.elim i
  case fold₂ | cusp₂ | fold | cuspInversion | cusp | swallowtail =>
    exact ⟨0, key (by simp [SingularityKind.normalForm]; fun_prop)
      fun v => by simp (disch := fun_prop) [SingularityKind.normalForm] <;> ring⟩
  case morse₂ | morse2D | morse2DRelation | cuspFlip =>
    exact ⟨1, key (by simp [SingularityKind.normalForm]; fun_prop)
      fun v => by simp (disch := fun_prop) [SingularityKind.normalForm] <;> ring⟩

/-- The identity, a local diffeomorphism, has no index of any singularity type at any point. -/
theorem not_hasIndexAt_id {n : ℕ} (k : SingularityKind n) (i : k.Index) (p : Fin n → ℝ) :
    ¬ HasIndexAt 𝓘(ℝ, Fin n → ℝ) k i id p := by
  rintro ⟨φ, hφ, hp, e, ψ, hψ, h⟩
  obtain ⟨D, -, hD⟩ := hasFDerivAt_coord hφ hp e
  obtain ⟨j, hj⟩ := exists_hasFDerivAt_zero k i
  obtain ⟨L, hL⟩ := hψ.contDiffOn_and_hasFDerivAt.2
  have hy : e (φ.extend 𝓘(ℝ, Fin n → ℝ) p - φ.extend 𝓘(ℝ, Fin n → ℝ) p) = 0 := by simp
  have h1 := (hy.symm ▸ hj).comp p hD
  have h2 : HasFDerivAt (fun x => ψ x j)
      ((ContinuousLinearMap.proj j).comp (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) p :=
    hasFDerivAt_pi'.1 hL j
  have h3 := h2.unique (h1.congr_of_eventuallyEq (h.mono fun x hx => congrFun hx j))
  have h4 := congrArg (fun A => A (L.symm (Pi.single j 1))) h3
  simp at h4

/-- The projection of the plane to the line matters: `(x₀, x₁²)` folds the plane along a line,
but it is not the fold of the type `fold₂`, whose lines of critical values cross the fibres of
the projection. -/
theorem not_hasIndexAt_fold₂_across (ε : ℤˣ) :
    ¬ HasIndexAt 𝓘(ℝ, Fin 2 → ℝ) SingularityKind.fold₂ ε
      (fun x : Fin 2 → ℝ => ![x 0, x 1 ^ 2]) 0 := by
  rintro ⟨φ, hφ, hp, e, ψ, hψ, h⟩
  set f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![x 0, x 1 ^ 2]
  obtain ⟨D, hDs, hD⟩ := hasFDerivAt_coord hφ hp e
  obtain ⟨L, hL⟩ := hψ.2.1
  let Df : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, 0]
  have hf : HasFDerivAt f Df 0 := by
    refine hasFDerivAt_pi'.2 fun j => ?_
    fin_cases j
    · exact (hasFDerivAt_apply (𝕜 := ℝ) 0 (0 : Fin 2 → ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [Df])
    · exact ((hasFDerivAt_apply (𝕜 := ℝ) 1 (0 : Fin 2 → ℝ)).pow 2).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [Df])
  have hL0 : ∀ r : ℝ, (L (Pi.single 0 r)) 1 = 0 := by
    intro r
    have hl : HasDerivAt (fun t : ℝ => f 0 + Pi.single 0 t) (Pi.single 0 1) 0 := by
      have h := (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ))
        (Pi.single (0 : Fin 2) (1 : ℝ))).const_add (f 0)
      simpa [← Pi.single_smul] using h
    have hb : f 0 = f 0 + Pi.single 0 (0 : ℝ) := by simp
    have hd := hasDerivAt_pi.1 ((hb ▸ hL).comp_hasDerivAt (0 : ℝ) hl) 1
    have hz : (L (Pi.single 0 1)) 1 = 0 := by
      refine hd.unique ((hasDerivAt_const (0 : ℝ) (ψ (f 0) 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_))
      exact apply_add_single_succ hψ t 0
    rw [show (Pi.single 0 r : Fin 2 → ℝ) = r • Pi.single 0 1 by
      rw [← Pi.single_smul]; simp, map_smul]
    simp [hz]
  have h1 : HasFDerivAt (fun x => ψ (f x) 1)
      ((ContinuousLinearMap.proj 1).comp ((L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).comp Df)) 0 :=
    hasFDerivAt_pi'.1 (hL.comp (0 : Fin 2 → ℝ) hf) 1
  have h2 := h1.unique ((hasFDerivAt_pi'.1 hD 1).congr_of_eventuallyEq (h.mono fun x hx =>
    (congrFun hx 1).trans (by simp [SingularityKind.normalForm])))
  obtain ⟨v, hv⟩ := hDs (Pi.single 1 1)
  have h3 := congrArg (fun A => A v) h2
  have hDf : Df v = Pi.single 0 (v 0) := by ext j; fin_cases j <;> simp [Df]
  simp [hv, hDf, hL0] at h3

/-- The coordinates `(x₀, x₁, t)` of the model of a surface times an interval. -/
noncomputable def joinCoord :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => ![y.1 0, y.1 1, y.2 0]
      invFun := fun v => (!₂[v 0, v 1], !₂[v 2])
      map_add' := fun y z => by ext j; fin_cases j <;> simp
      map_smul' := fun a y => by ext j; fin_cases j <;> simp
      left_inv := fun y => by
        refine Prod.ext ?_ ?_ <;> ext j <;> fin_cases j <;> simp
      right_inv := fun v => by ext j; fin_cases j <;> simp }

/-- On the plane times the unit interval the fold `(ε x₀², x₁, t)` has the index `ε` at the
points `(0, 0, t)`, `t < 1`: at the boundary point `t = 0` and at interior points. -/
theorem hasIndexAt_fold_prod_unitInterval (ε : ℤˣ) {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) < 1) :
    HasIndexAt ((𝓡 2).prod (𝓡∂ 1)) SingularityKind.fold ε
      (fun q : EuclideanSpace ℝ (Fin 2) × Icc (0 : ℝ) 1 =>
        ![((ε : ℤ) : ℝ) * q.1 0 ^ 2, q.1 1, (q.2 : ℝ)]) (0, t) := by
  have hshift : IsTriangularChartAt (fun y : Fin 3 → ℝ => y - ![0, 0, (t : ℝ)])
      ![((ε : ℤ) : ℝ) * (0 : EuclideanSpace ℝ (Fin 2)) 0 ^ 2, (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (t : ℝ)] :=
    ⟨⟨univ, univ_mem, (contDiff_id.sub contDiff_const).contDiffOn⟩,
      ⟨ContinuousLinearEquiv.refl ℝ _, (hasFDerivAt_id _).sub_const _⟩,
      fun j y y' h => by simp [h j le_rfl],
      fun j => by
        have h : HasFDerivAt (fun y : Fin 3 → ℝ => y - ![0, 0, (t : ℝ)])
            (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
            ![((ε : ℤ) : ℝ) * (0 : EuclideanSpace ℝ (Fin 2)) 0 ^ 2,
              (0 : EuclideanSpace ℝ (Fin 2)) 1, (t : ℝ)] := (hasFDerivAt_id _).sub_const _
        rw [h.fderiv]
        simp⟩
  refine ⟨chartAt _ (0, t), IsManifold.chart_mem_maximalAtlas _, mem_chart_source _ _,
    joinCoord, _, hshift, Eventually.of_forall fun q => ?_⟩
  simp [SingularityKind.normalForm, prodChartedSpace_chartAt, chartAt_self_eq, ht,
    IccLeftChart_apply, joinCoord]

end GenericMap.SingularityIndexSanity

namespace ComplementaryLemmas.Swallowtail

open GenericMap GenericMap.SingularityIndexSanity Asymptotics Filter Function Set
open scoped Manifold ContDiff Topology

/-- In dimension three the orientations are kept if the three lower right minors of the derivative
of the inverse change of coordinates are positive. -/
theorem isOrientedChartAt_iff_minors {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {b : Fin 3 → ℝ}
    {e : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (he : HasFDerivAt ψ (e : _ →L[ℝ] _) b)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : ∀ j k, e.symm (Pi.single k 1) j = C j k) :
    IsOrientedChartAt ψ b ↔ (∃ U ∈ 𝓝 b, ContDiffOn ℝ ∞ ψ U) ∧
      0 < C.det ∧ 0 < C 1 1 * C 2 2 - C 1 2 * C 2 1 ∧ 0 < C 2 2 := by
  have hdet : ∀ i : Fin 3, (Matrix.of fun j k : {j // i ≤ j} => e.symm (Pi.single k.1 1) j.1).det =
      ![C.det, C 1 1 * C 2 2 - C 1 2 * C 2 1, C 2 2] i := by
    intro i
    rw [show (Matrix.of fun j k : {j // i ≤ j} => e.symm (Pi.single k.1 1) j.1) =
      C.submatrix Subtype.val Subtype.val from by ext j k; exact hC _ _]
    fin_cases i
    · exact Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun j => Fin.zero_le j) C
    · let f : Fin 2 ≃ {j : Fin 3 // 1 ≤ j} :=
        { toFun := fun j => ⟨j.succ, by simp [Fin.le_def]⟩
          invFun := fun j => ⟨j.1.1 - 1, by lia⟩
          left_inv := fun j => by simp
          right_inv := fun j => by ext; have := j.2; simp; lia }
      have := Matrix.det_submatrix_equiv_self f (C.submatrix Subtype.val Subtype.val)
      rw [Matrix.det_fin_two] at this
      exact this.symm
    · let f : Fin 1 ≃ {j : Fin 3 // 2 ≤ j} :=
        { toFun := fun j => ⟨2, le_rfl⟩
          invFun := fun j => 0
          left_inv := fun j => by lia
          right_inv := fun j => by ext; have := j.2; lia }
      have := Matrix.det_submatrix_equiv_self f (C.submatrix Subtype.val Subtype.val)
      rw [Matrix.det_fin_one] at this
      exact this.symm
  refine and_congr_right fun _ => ⟨fun ⟨e', he', h⟩ => ?_, fun h => ⟨e, he, fun i => ?_⟩⟩
  · obtain rfl : e' = e := by
      exact ContinuousLinearEquiv.coe_injective (he'.unique he)
    simp only [hdet] at h
    exact ⟨h 0, h 1, h 2⟩
  · rw [hdet]
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]

/-- The coordinates `(y₀ - y₂, y₁, y₀)` keep the orientations of the target and of its images,
although their last component depends on the first coordinate only. -/
theorem isOrientedChartAt_turn (b : Fin 3 → ℝ) :
    IsOrientedChartAt (fun y => ![y 0 - y 2, y 1, y 0]) b := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => ![y 0 - y 2, y 1, y 0]
      invFun := fun v => ![v 2, v 1, v 2 - v 0]
      map_add' := fun y z => by ext j; fin_cases j <;> simp; ring
      map_smul' := fun r y => by ext j; fin_cases j <;> simp; ring
      left_inv := fun y => by ext j; fin_cases j <;> simp
      right_inv := fun v => by ext j; fin_cases j <;> simp }
  refine (isOrientedChartAt_iff_minors e.hasFDerivAt (C := !![0, 0, 1; 0, 1, 0; -1, 0, 1])
    fun j k => ?_).2 ⟨⟨_, univ_mem, e.contDiff.contDiffOn⟩, ?_, ?_, ?_⟩
  · fin_cases j <;> fin_cases k <;> simp [e]
  · simp [Matrix.det_fin_three]
  · simp
  · simp

/-- If coordinates `ψ` vanish at `b` and have an invertible derivative there, then the limit of
multiples of `ψ (q a)` gives that of the same multiples of `q a - b`. -/
theorem tendsto_smul_sub {V α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ψ : V → V}
    {b v : V} {e : V ≃L[ℝ] V} (he : HasFDerivAt ψ (e : V →L[ℝ] V) b) (hb : ψ b = 0)
    {l : Filter α} {q : α → V} (hq : Tendsto q l (𝓝 b)) {c : α → ℝ}
    (h : Tendsto (fun a => c a • ψ (q a)) l (𝓝 v)) :
    Tendsto (fun a => c a • (q a - b)) l (𝓝 (e.symm v)) := by
  have h₁ : (fun a => q a - b - e.symm (ψ (q a))) =o[l] fun a => ψ (q a) := by
    have hO : (fun a => q a - b) =O[l] fun a => ψ (q a) := by
      simpa [comp_def, hb] using (he.isTheta_sub e.toHomeomorph.isInducing).2.comp_tendsto hq
    have h₂ := ((e.symm : V →L[ℝ] V).isBigO_comp (fun a => ψ (q a) - e (q a - b)) l).trans_isLittleO
      ((by simpa [comp_def, hb] using he.isLittleO.comp_tendsto hq :
        (fun a => ψ (q a) - e (q a - b)) =o[l] fun a => q a - b).trans_isBigO hO)
    simpa using h₂.neg_left
  have h₃ := ((isBigO_refl c l).smul_isLittleO h₁).trans_isBigO (h.isBigO_one ℝ)
  simpa [smul_sub] using ((isLittleO_one_iff ℝ).1 h₃).add ((e.symm.continuous.tendsto v).comp h)

/-- The normal form of the swallowtail changes the first coordinate only. -/
theorem normalForm_swallowtail_eq_update (ε : ℤˣ × ℤˣ) :
    SingularityKind.swallowtail.normalForm ε = fun x => update x 0 (((ε.1 : ℤ) : ℝ) * x 0 ^ 4 +
      x 1 * x 0 + ((ε.2 : ℤ) : ℝ) * x 2 * x 0 ^ 2) := by
  ext x j
  fin_cases j <;> rfl

/-- Signs that agree up to a positive factor are equal. -/
theorem unit_eq_of_nonneg {ε ε' : ℤˣ} {r : ℝ} (hr : 0 < r)
    (h : 0 ≤ ((ε : ℤ) : ℝ) * (((ε' : ℤ) : ℝ) * r)) : ε' = ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · rfl
  · simp at h; linarith
  · simp at h; linarith
  · rfl

/-- A swallowtail in normal form has the index of its signs and no other one. -/
theorem hasIndexAt_swallowtail_iff (ε ε' : ℤˣ × ℤˣ) :
    HasIndexAt 𝓘(ℝ, Fin 3 → ℝ) SingularityKind.swallowtail ε'
      (SingularityKind.swallowtail.normalForm ε) 0 ↔ ε' = ε := by
  refine ⟨fun h => ?_, by rintro rfl; exact hasIndexAt_normalForm _ _⟩
  obtain ⟨σ, ψ, h, hψ⟩ := h.exists_reads
  obtain ⟨e, he, -⟩ := hψ.2
  set F := SingularityKind.swallowtail.normalForm ε with hF
  have hF₀ : F 0 = 0 := by
    rw [hF, normalForm_swallowtail_eq_update]
    simp
  rw [hF₀] at he
  have hFc : Continuous F := by
    rw [hF, normalForm_swallowtail_eq_update]
    fun_prop
  have hψ₀ : ψ 0 = 0 := by
    have := h.eq.self_of_nhds
    rw [h.map_zero, hF₀, normalForm_swallowtail_eq_update] at this
    simpa using this
  -- the limits of multiples of the values of `F` along a curve
  have key : ∀ {y : ℝ → Fin 3 → ℝ} {c : ℝ → ℝ} {v : Fin 3 → ℝ}, Tendsto y (𝓝[≠] 0) (𝓝 0) →
      Tendsto (fun s => c s • SingularityKind.swallowtail.normalForm ε' (y s)) (𝓝[≠] 0) (𝓝 v) →
      Tendsto (fun s => c s • F (σ (y s))) (𝓝[≠] 0) (𝓝 (e.symm v)) := by
    intro y c v hy hv
    have hq := (h.tendsto_map hFc).comp hy
    rw [hF₀] at hq
    simpa using tendsto_smul_sub he hψ₀ hq (hv.congr' (by
      filter_upwards [hy.eventually h.eq] with s hs
      simp [hs]))
  have hσ : Tendsto σ (𝓝 0) (𝓝 0) := by
    obtain ⟨A, hA⟩ := h.source.self_of_nhds
    simpa [h.map_zero] using hA.continuousAt.tendsto
  -- the image of the derivative is the plane on which the first coordinate vanishes
  have hC₀ : ∀ j : Fin 3, j ≠ 0 → e.symm (Pi.single j 1) 0 = 0 := by
    intro j hj
    obtain ⟨A, hA⟩ := h.source.self_of_nhds
    have hs : HasDerivAt (fun s : ℝ => (Pi.single j s : Fin 3 → ℝ)) (Pi.single j 1) 0 := by
      simpa [← Pi.single_smul] using
        (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin 3 → ℝ)
    have hs₀ := hs.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [Pi.single_zero] at hs₀
    have hP : HasFDerivAt (fun x => F x 0) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) (σ 0) := by
      have h₁ : DifferentiableAt ℝ (fun x : Fin 3 → ℝ => ((ε.1 : ℤ) : ℝ) * x 0 ^ 3 + x 1 +
        ((ε.2 : ℤ) : ℝ) * x 2 * x 0) 0 := by fun_prop
      rw [h.map_zero]
      refine (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) 0).mul h₁.hasFDerivAt).congr_fderiv
        (by simp)).congr_of_eventuallyEq (.of_forall fun x => ?_)
      simp [hF, normalForm_swallowtail_eq_update]
      ring
    have h₂ := ((hP.comp _ hA).comp_hasDerivAt_of_eq (0 : ℝ) hs (by simp)).tendsto_slope_zero
    refine tendsto_nhds_unique ((continuous_apply 0).continuousAt.tendsto.comp
      (key (c := fun s => s⁻¹) hs₀ (v := Pi.single j 1) ?_)) (h₂.congr fun s => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      ext l
      fin_cases j <;> fin_cases l <;> simp_all [normalForm_swallowtail_eq_update]
    · simp [h.map_zero, hF₀]
  rw [hF₀] at hψ
  obtain ⟨-, h₀, h₁, h₂⟩ := (isOrientedChartAt_iff_minors he
    (C := .of fun j k => e.symm (Pi.single k 1) j) fun _ _ => rfl).1 hψ
  rw [Matrix.det_fin_three] at h₀
  simp only [Matrix.of_apply, hC₀ 1 one_ne_zero, hC₀ 2 (by decide)] at h₀ h₁ h₂
  have h₀ : 0 < e.symm (Pi.single 0 1) 0 := pos_of_mul_pos_left (by linarith) h₁.le
  have hsq : ∀ δ : ℤˣ, ((δ : ℤ) : ℝ) * ((δ : ℤ) : ℝ) = 1 := fun δ => by
    rcases Int.units_eq_one_or δ with rfl | rfl <;> simp
  have hε : ε'.1 = ε.1 := by
    have hy : Tendsto (fun s : ℝ => (Pi.single 0 s : Fin 3 → ℝ)) (𝓝[≠] 0) (𝓝 0) :=
      ((continuous_single (A := fun _ : Fin 3 => ℝ) 0).tendsto' 0 0 (Pi.single_zero 0)).mono_left
        nhdsWithin_le_nhds
    have hl := key (c := fun s => (s ^ 4)⁻¹) hy (v := ((ε'.1 : ℤ) : ℝ) • Pi.single 0 1)
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs : s ≠ 0 := hs
        ext l
        fin_cases l <;> simp [normalForm_swallowtail_eq_update]
        field_simp))
    have hx := (((continuous_apply 0).tendsto' (0 : Fin 3 → ℝ) 0 rfl).comp hσ).comp hy
    have hl := tendsto_pi_nhds.1 hl
    have hl := ((((hl 0).sub ((hl 1).mul hx)).sub
      (((hl 2).mul (hx.pow 2)).const_mul ((ε.2 : ℤ) : ℝ))).const_mul ((ε.1 : ℤ) : ℝ))
    refine unit_eq_of_nonneg h₀ (ge_of_tendsto' (x := 𝓝[≠] 0)
      (f := fun s => (s ^ 4)⁻¹ * σ (Pi.single 0 s) 0 ^ 4) ?_ fun s => by positivity)
    convert hl using 2
    · simp [hF, normalForm_swallowtail_eq_update]
      linear_combination - (_ ^ 4)⁻¹ * σ (Pi.single 0 _) 0 ^ 4 * hsq ε.1
    · simp
  let y : ℝ → Fin 3 → ℝ := fun s => ![s, 8 * ((ε'.1 : ℤ) : ℝ) * s ^ 3,
    -6 * ((ε'.1 : ℤ) : ℝ) * ((ε'.2 : ℤ) : ℝ) * s ^ 2]
  have hy : Tendsto y (𝓝[≠] 0) (𝓝 0) := by
    refine ((by fun_prop : Continuous y).tendsto' 0 0 ?_).mono_left nhdsWithin_le_nhds
    ext l
    fin_cases l <;> simp [y]
  have hl := key (c := fun s => (s ^ 2)⁻¹) hy
    (v := (-6 * ((ε'.1 : ℤ) : ℝ) * ((ε'.2 : ℤ) : ℝ)) • Pi.single 2 1) ?_
  · have hc : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
        6 * ((ε.1 : ℤ) : ℝ) * σ (y s) 0 ^ 2 + ((ε.2 : ℤ) : ℝ) * σ (y s) 2 = 0 := by
      filter_upwards [hy.eventually (h.hasContact hFc 3)] with s hs
      rw [hF, normalForm_swallowtail_eq_update, normalForm_swallowtail_eq_update] at hs
      refine ((hs (hasContact_of_isBigO ?_)).coeff_three (by fun_prop)
        (A := 4 * ((ε.1 : ℤ) : ℝ) * σ (y s) 0 ^ 3 + σ (y s) 1 +
          2 * ((ε.2 : ℤ) : ℝ) * σ (y s) 2 * σ (y s) 0)
        (G := fun u => 4 * ((ε.1 : ℤ) : ℝ) * σ (y s) 0 + ((ε.1 : ℤ) : ℝ) * u)
        (by fun_prop) fun u => ?_).2
      · have hG : Continuous fun t : ℝ => ((ε'.1 : ℤ) : ℝ) * (4 * s + t) := by fun_prop
        refine ((hG.continuousAt.isBigO_one ℝ).mul (isBigO_refl (fun t : ℝ => t ^ 3) (𝓝 0))).congr
          (fun t => ?_) fun t => one_mul _
        simp [y]
        linear_combination (6 * ((ε'.1 : ℤ) : ℝ) * s ^ 2 * ((s + t) ^ 2 - s ^ 2)) * hsq ε'.2
      · simp
        ring
    refine Prod.ext hε (unit_eq_of_nonneg h₂ (ge_of_tendsto (x := 𝓝[≠] 0)
      (f := fun s => (s ^ 2)⁻¹ * σ (y s) 0 ^ 2) ?_ (.of_forall fun s => by positivity)))
    convert ((tendsto_pi_nhds.1 hl 2).const_mul (-((ε.1 : ℤ) : ℝ) * ((ε.2 : ℤ) : ℝ) / 6)).congr' ?_
      using 2
    · simp [hε]
      linear_combination - ((ε.2 : ℤ) : ℝ) * ((ε'.2 : ℤ) : ℝ) * e.symm (Pi.single 2 1) 2 * hsq ε.1
    · filter_upwards [hc] with s hs
      simp [hF, normalForm_swallowtail_eq_update]
      linear_combination (-((ε.1 : ℤ) : ℝ) * (s ^ 2)⁻¹ / 6) * hs +
        (s ^ 2)⁻¹ * σ (y s) 0 ^ 2 * hsq ε.1
  · have hc : Continuous fun s : ℝ => ![3 * ((ε'.1 : ℤ) : ℝ) * s ^ 2, 8 * ((ε'.1 : ℤ) : ℝ) * s,
      -6 * ((ε'.1 : ℤ) : ℝ) * ((ε'.2 : ℤ) : ℝ)] := by fun_prop
    refine ((hc.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds).congr' ?_
    · ext l
      fin_cases l <;> simp
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : s ≠ 0 := hs
      ext l
      fin_cases l <;> simp [y, normalForm_swallowtail_eq_update] <;> field_simp
      linear_combination 6 * hsq ε'.2

/-- Changes of signs of the coordinates. -/
def signs {n : ℕ} (s : Fin n → ℤˣ) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun j =>
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.map (Int.castRingHom ℝ).toMonoidHom (s j))

@[simp]
theorem signs_apply {n : ℕ} (s : Fin n → ℤˣ) (v : Fin n → ℝ) (j : Fin n) :
    signs s v j = v j * ((s j : ℤ) : ℝ) := rfl

/-- The square of a sign is one. -/
theorem cast_mul_self (δ : ℤˣ) : ((δ : ℤ) : ℝ) * ((δ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or δ with rfl | rfl <;> simp

@[simp]
theorem signs_symm_apply {n : ℕ} (s : Fin n → ℤˣ) (v : Fin n → ℝ) (j : Fin n) :
    (signs s).symm v j = v j * ((s j : ℤ) : ℝ) := by
  rw [← Int.units_inv_eq_self (s j)]
  rfl

/-- A number other than zero has a sign. -/
theorem exists_pos_mul {r : ℝ} (hr : r ≠ 0) : ∃ δ : ℤˣ, 0 < r * ((δ : ℤ) : ℝ) := by
  rcases lt_or_gt_of_ne hr with h | h
  · exact ⟨-1, by simpa⟩
  · exact ⟨1, by simpa⟩

/-- **Every swallowtail in general position has an index.** Suppose that a map takes the normal
form of a swallowtail in any smooth coordinates of the source and the target, and let `C` be the
derivative of the inverse change of coordinates of the target. The last two columns of `C` span the
tangent plane of the swallowtail, and the last one gives the direction of its cuspidal edges. If
the plane is transverse to the fibres of the first projection and this direction to those of the
second one, then the map has an index. -/
theorem exists_hasIndexAt_swallowtail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → Fin 3 → ℝ} {p : M} {φ : OpenPartialHomeomorph M H}
    (hφ : φ ∈ IsManifold.maximalAtlas I ∞ M) (hp : p ∈ φ.source) {e : E ≃L[ℝ] (Fin 3 → ℝ)}
    {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hψ : ∃ U ∈ 𝓝 (f p), ContDiffOn ℝ ∞ ψ U)
    {B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hB : HasFDerivAt ψ (B : _ →L[ℝ] _) (f p))
    {ε : ℤˣ × ℤˣ} (h : ∀ᶠ x in 𝓝 p, ψ (f x) =
      SingularityKind.swallowtail.normalForm ε (e (φ.extend I x - φ.extend I p)))
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : ∀ j k, B.symm (Pi.single k 1) j = C j k)
    (h₁ : C 1 1 * C 2 2 - C 1 2 * C 2 1 ≠ 0) (h₂ : C 2 2 ≠ 0) :
    ∃ ε', HasIndexAt I SingularityKind.swallowtail ε' f p := by
  have h₀ : C.det ≠ 0 := by
    rw [show C = LinearMap.toMatrix' (B.symm : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) by
      ext j k
      rw [LinearMap.toMatrix'_apply, ← hC]
      rfl, LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' B.symm.toLinearEquiv).ne_zero
  obtain ⟨s₀, hs₀⟩ := exists_pos_mul h₀
  obtain ⟨s₁, hs₁⟩ := exists_pos_mul h₁
  obtain ⟨s₂, hs₂⟩ := exists_pos_mul h₂
  refine ⟨(s₀ * s₁ * ε.1, s₀ * s₁ * s₂ * ε.2), φ, hφ, hp, e.trans (signs ![s₀ * s₂, s₁ * s₂, s₂]),
    signs ![s₀ * s₁, s₁ * s₂, s₂] ∘ ψ, ?_, ?_⟩
  · refine (isOrientedChartAt_iff_minors (e := B.trans (signs ![s₀ * s₁, s₁ * s₂, s₂]))
      ((signs _).hasFDerivAt.comp _ hB)
      (C := .of fun j k => ((![s₀ * s₁, s₁ * s₂, s₂] k : ℤ) : ℝ) * C j k) fun j k => ?_).2
      ⟨?_, ?_, ?_, ?_⟩
    · have hs (t : Fin 3 → ℤˣ) :
          (signs t).symm (Pi.single k 1) = ((t k : ℤ) : ℝ) • Pi.single k 1 := by
        ext l
        rw [signs_symm_apply]
        rcases eq_or_ne l k with rfl | hl <;> simp_all
      rw [ContinuousLinearEquiv.symm_trans_apply, hs, map_smul, Pi.smul_apply, hC]
      rfl
    · obtain ⟨U, hU, h⟩ := hψ
      exact ⟨U, hU, (signs _).contDiff.comp_contDiffOn h⟩
    · rw [Matrix.det_mul_row]
      convert hs₀ using 1
      simp [Fin.prod_univ_three]
      linear_combination C.det * s₀ * ((s₂ : ℤ) : ℝ) ^ 2 * (cast_mul_self s₁) +
        C.det * s₀ * (cast_mul_self s₂)
    · convert hs₁ using 1
      simp
      linear_combination (C 1 1 * C 2 2 - C 1 2 * C 2 1) * s₁ * cast_mul_self s₂
    · simpa [mul_comm] using hs₂
  · filter_upwards [h] with x hx
    ext l
    rcases Int.units_eq_one_or s₀ with rfl | rfl <;>
      rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or s₂ with rfl | rfl <;> fin_cases l <;>
      simp [hx, SingularityKind.normalForm] <;> ring

/-- The linear coordinates `(v₀, v₁, v₂ + a v₁)`. -/
noncomputable def shear (a : ℝ) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![v 0, v 1, v 2 + a * v 1]
      invFun := fun v => ![v 0, v 1, v 2 - a * v 1]
      map_add' := fun v w => by ext j; fin_cases j <;> simp; ring
      map_smul' := fun r v => by ext j; fin_cases j <;> simp; ring
      left_inv := fun v => by ext j; fin_cases j <;> simp
      right_inv := fun v => by ext j; fin_cases j <;> simp }

/-- A swallowtail in another position with respect to the last projection: `x₂ + a x₁` takes the
place of the parameter `x₂` of the normal form. It has the index of its signs. -/
theorem hasIndexAt_swallowtail_shear (ε : ℤˣ × ℤˣ) (a : ℝ) :
    HasIndexAt 𝓘(ℝ, Fin 3 → ℝ) SingularityKind.swallowtail ε (fun x : Fin 3 → ℝ =>
      ![((ε.1 : ℤ) : ℝ) * x 0 ^ 4 + x 1 * x 0 + ((ε.2 : ℤ) : ℝ) * (x 2 + a * x 1) * x 0 ^ 2,
        x 1, x 2]) 0 := by
  refine ⟨.refl _, Manifold.refl_mem_maximalAtlas ∞, mem_univ _, shear a, shear a,
    (isOrientedChartAt_iff_minors (shear a).hasFDerivAt
      (C := !![1, 0, 0; 0, 1, 0; 0, -a, 1]) fun j k => ?_).2
      ⟨⟨_, univ_mem, (shear a).contDiff.contDiffOn⟩, ?_, ?_, ?_⟩, .of_forall fun x => ?_⟩
  · fin_cases j <;> fin_cases k <;> simp [shear]
  · simp [Matrix.det_fin_three]
  · simp
  · simp
  · ext j
    fin_cases j <;> simp [shear, SingularityKind.normalForm]

/-- Coordinates of the target compatible with the projections do not bring this swallowtail to any
normal form unless `a = 0`: this is why a swallowtail is read in other coordinates. -/
theorem not_exists_isTriangularChartAt_swallowtail_shear (ε ε' : ℤˣ × ℤˣ) {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin 3 → ℝ) ∞ (Fin 3 → ℝ), 0 ∈ φ.source ∧
      ∃ (e : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (ψ : (Fin 3 → ℝ) → Fin 3 → ℝ),
        IsTriangularChartAt ψ 0 ∧ ∀ᶠ x in 𝓝 0,
          ψ ![((ε.1 : ℤ) : ℝ) * x 0 ^ 4 + x 1 * x 0 + ((ε.2 : ℤ) : ℝ) * (x 2 + a * x 1) * x 0 ^ 2,
            x 1, x 2] = SingularityKind.swallowtail.normalForm ε'
              (e (φ.extend 𝓘(ℝ, Fin 3 → ℝ) x - φ.extend 𝓘(ℝ, Fin 3 → ℝ) 0)) := by
  rintro ⟨φ, hφ, h₀, e, ψ, ⟨⟨U, hU, hψ⟩, -, ht, hp⟩, h⟩
  have hφ' : ContDiffAt ℝ 1 φ 0 := mod_cast contDiffAt_infty.1
    ((contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)).contDiffAt
      (φ.open_source.mem_nhds h₀)) 1
  exact ha (eq_zero_of_swallowtail_normalForm (by simp) (by simp)
    (mod_cast contDiffAt_infty.1 (hψ.contDiffAt hU) 2)
    (g := fun x => e (φ.extend 𝓘(ℝ, Fin 3 → ℝ) x - φ.extend 𝓘(ℝ, Fin 3 → ℝ) 0))
    (e.contDiff.contDiffAt.comp _ (hφ'.sub contDiffAt_const)) (by simp)
    (φ.open_source.mem_nhds h₀) (fun x hx y hy hxy => φ.injOn hx hy (by simpa using hxy))
    (fun y y' h₁ h₂ => ht 1 y y' fun j hj => by fin_cases j <;> simp_all)
    (fun y y' h₂ => ht 2 y y' fun j hj => by fin_cases j <;> simp_all) (hp 0).ne' h)

end ComplementaryLemmas.Swallowtail
