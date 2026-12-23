import Canon.AlgebraicTopology.FactorizationHomology.Basic
import Canon.CategoryTheory.Monoidal.Symmetric.Opposite
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.Manifold.PuncturedPlaneMfld
import Canon.Lemmas.Manifold.TwoChartLine
import Canon.Manifold.Orientation.Euclidean
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Topology.LocallyConstant.Basic
import Canon.AlgebraicTopology.FactorizationHomology.Basic.Witnesses.MarkedDiscs

/-!
# Tests for oriented manifolds, spaces of embeddings and disjoint covers

* `IsotopyDiscAlgebra.IsDisjointCover`: a pair of embeddings `i : X ⟶ Z`, `j : Y ⟶ Z` is a disjoint
  cover when `Z` is the disjoint union of their images. The tests take the category of smooth
  manifolds and open embeddings with its identity functor.
* `SmoothMfld.Orientation`: `ℝⁿ` has exactly two orientations, of constant sign `1` and `-1`; a
  sign field that changes sign is not one; on `ℝⁿ ⊔ ℝⁿ` the two parts are oriented
  independently; an orientation pulls back along an embedding, with the Jacobian sign of the
  embedding as a factor. On the two-chart line, whose preferred chart is the identity on the
  negative half line and the reflection elsewhere, there is an orientation, and every
  orientation changes sign at the origin. Taking the sign against the preferred charts is a
  bijection from the orientations of the tangent spaces, `Manifold.Orientation`, to these
  orientations, and the morphisms of oriented manifolds are the embeddings that preserve the
  orientations of the tangent spaces.
* `SmoothMfld.smoothCompactOpen`: evaluation at a point is continuous, first derivatives and
  the derivatives of every higher order are controlled, uniformly on compact sets but not on
  the whole of `ℝⁿ`, straight paths `t ↦ id + t • h` of maps of `ℝⁿ` are continuous, and the
  topology is not discrete.
* `OrientedMfld.embeddingSpace`: `Emb^or(ℝⁿ, ℝⁿ)` contains the translations, which form
  continuous paths (isotopies), and contains the point reflection exactly for even `n`; the
  space is Hausdorff and evaluation at a point is continuous on it; `Emb^or(∅, M)` is a point
  and `Emb^or(ℝⁿ, ∅)` is empty; `Emb^or(ℝ⁰, N)` is empty when the point of `N` has sign `-1`;
  the fold map `ℝⁿ ⊔ ℝⁿ → ℝⁿ`, a local diffeomorphism that is not injective, is not in
  `Emb^or(ℝⁿ ⊔ ℝⁿ, ℝⁿ)`, and `Emb^or(ℝ⁰ ⊔ ℝ⁰, ℝ⁰)` is empty.
* `OrientedMfld`: `ℝⁿ` with its standard and with its reversed orientation are two different
  objects, and the identity map is not a morphism between them; `ℝⁿ ⊔ ℝⁿ` with the standard
  orientation is the monoidal square of `ℝⁿ`.
* `SmoothMfld.Orientation.sum`, `SmoothMfld.Orientation.empty`: the sum is the orientation of the
  monoidal product and is determined by its two restrictions; the empty manifold has a single
  orientation, that of the monoidal unit.
* `OrientedMfld.toSmooth`: the underlying manifold, whatever the orientation; the functor is
  faithful and, on the line, not full.
* `Disc.euclidean` and the unions of discs: `ℝⁿ` and the empty manifold are disjoint unions of
  discs, of one disc and of none; in dimension zero every point of a disjoint union of discs has
  sign `1`, so that the point with the opposite orientation is none. The object `ℝⁿ` of the
  category of discs is the oriented manifold `ℝⁿ`: it has a point and is connected, so it is
  neither the empty union of discs nor a union of several. A connected union of discs is simply
  connected, being one disc; so the oriented punctured plane is none, although four half-planes,
  each a disc, cover it with overlaps.
* `IsotopyDiscAlgebra` on the oriented discs: the locally constant functions with values in a
  set `S` form such an algebra in the opposite of the category of sets, with restriction along
  embeddings and the pair of restrictions as multiplication. Its underlying object is the set of
  locally constant functions on `ℝⁿ`, a copy of `S`; for `S` with two elements it is in bijection
  neither with the value on the empty union of discs, a point, nor with its monoidal square. For
  every disc algebra the monoidal square of the underlying object is the value on `ℝⁿ ⊔ ℝⁿ`, the
  unit is one from both sides, and it is natural.
-/

namespace IsotopyDiscAlgebra.Sanity

open CategoryTheory Manifold Topology
open scoped ContDiff

/-- The inclusion of the first part of a disjoint union of manifolds. -/
noncomputable def inl {n : ℕ} (M N : SmoothMfld n) : M ⟶ M.sum N :=
  SmoothMfld.homMk Sum.inl IsOpenEmbedding.inl fun x =>
    ⟨SmoothMfld.inlPartialDiffeomorph M N x, Set.mem_univ x, fun _ _ => rfl⟩

/-- The inclusion of the second part of a disjoint union of manifolds. -/
noncomputable def inr {n : ℕ} (M N : SmoothMfld n) : N ⟶ M.sum N :=
  SmoothMfld.homMk Sum.inr IsOpenEmbedding.inr fun x =>
    ⟨SmoothMfld.inrPartialDiffeomorph M N x, Set.mem_univ x, fun _ _ => rfl⟩

/-- The source's case: the two parts of a disjoint union, such as two discs in `D ⊔ D`, form a
disjoint cover. -/
theorem isDisjointCover_inl_inr {n : ℕ} (M N : SmoothMfld n) :
    IsotopyDiscAlgebra.IsDisjointCover (𝟭 (SmoothMfld n)) (inl M N) (inr M N) := by
  refine ⟨Set.disjoint_left.2 ?_, Set.eq_univ_of_forall ?_⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Sum.inr_ne_inl hy
  · rintro (x | y)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩

/-- The order of the two embeddings does not matter. -/
theorem isDisjointCover_comm {n : ℕ} {D : Type*} [Category D] (U : D ⥤ SmoothMfld n)
    {X Y Z : D} (i : X ⟶ Z) (j : Y ⟶ Z) :
    IsotopyDiscAlgebra.IsDisjointCover U i j ↔ IsotopyDiscAlgebra.IsDisjointCover U j i :=
  ⟨fun h => ⟨h.1.symm, (Set.union_comm _ _).trans h.2⟩,
    fun h => ⟨h.1.symm, (Set.union_comm _ _).trans h.2⟩⟩

/-- A disjoint cover is a pair of embeddings that together give a bijection of the disjoint
union `X ⊔ Y` onto `Z`. -/
theorem isDisjointCover_iff_bijective {n : ℕ} {X Y Z : SmoothMfld n} (i : X ⟶ Z) (j : Y ⟶ Z) :
    IsotopyDiscAlgebra.IsDisjointCover (𝟭 (SmoothMfld n)) i j ↔
      Function.Bijective (Sum.elim i j : X.carrier ⊕ Y.carrier → Z.carrier) := by
  have hi : Function.Injective i := i.2.1.injective
  have hj : Function.Injective j := j.2.1.injective
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨?_, fun z => ?_⟩
    · rintro (x | y) (x' | y') h
      · exact congrArg Sum.inl (hi h)
      · exact (Set.disjoint_left.1 hd ⟨x, rfl⟩ ⟨y', h.symm⟩).elim
      · exact (Set.disjoint_left.1 hd ⟨x', rfl⟩ ⟨y, h⟩).elim
      · exact congrArg Sum.inr (hj h)
    · rcases (hc ▸ Set.mem_univ z : z ∈ Set.range i ∪ Set.range j) with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr y, rfl⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨Set.disjoint_left.2 ?_, Set.eq_univ_of_forall fun z => ?_⟩
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact Sum.inr_ne_inl (hinj (a₁ := Sum.inr y) (a₂ := Sum.inl x) hy)
    · obtain ⟨x | y, rfl⟩ := hsurj z
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨y, rfl⟩

/-- The cover of the unit law: an embedding of an empty manifold and the identity of `Z`. -/
theorem isDisjointCover_of_isEmpty {n : ℕ} {D : Type*} [Category D] (U : D ⥤ SmoothMfld n)
    {X Z : D} (e : X ⟶ Z) (h : IsEmpty (U.obj X).carrier) :
    IsotopyDiscAlgebra.IsDisjointCover U e (𝟙 Z) := by
  refine ⟨Set.disjoint_left.2 ?_, Set.eq_univ_of_forall fun z => Or.inr ⟨z, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact (h.false x).elim
  · rw [U.map_id]
    rfl

/-- Two embeddings with overlapping images are not a disjoint cover, although they may cover:
the identity of the disc `ℝⁿ` taken twice. -/
theorem not_isDisjointCover_id_id (n : ℕ) :
    ¬IsotopyDiscAlgebra.IsDisjointCover (𝟭 (SmoothMfld n)) (𝟙 (SmoothMfld.euclidean n))
      (𝟙 (SmoothMfld.euclidean n)) := by
  rintro ⟨hd, -⟩
  exact Set.disjoint_left.1 hd ⟨(0 : EuclideanSpace ℝ (Fin n)), rfl⟩
    ⟨(0 : EuclideanSpace ℝ (Fin n)), rfl⟩

/-- Two embeddings with disjoint images that miss a point are not a disjoint cover: the empty
manifold embedded twice in `∅ ⊔ ℝⁿ`. -/
theorem not_isDisjointCover_inl_inl_empty (n : ℕ) :
    ¬IsotopyDiscAlgebra.IsDisjointCover (𝟭 (SmoothMfld n))
      (inl (SmoothMfld.empty n) (SmoothMfld.euclidean n))
      (inl (SmoothMfld.empty n) (SmoothMfld.euclidean n)) := by
  rintro ⟨-, hc⟩
  have h : (Sum.inr 0 : Empty ⊕ EuclideanSpace ℝ (Fin n)) ∈
      Set.range (inl (SmoothMfld.empty n) (SmoothMfld.euclidean n)) ∪
        Set.range (inl (SmoothMfld.empty n) (SmoothMfld.euclidean n)) := hc ▸ Set.mem_univ _
  rcases h with ⟨x, -⟩ | ⟨x, -⟩ <;> exact x.elim

/-! ### The laws of the unit that follow from the others -/

section Units

open MonoidalCategory

variable {n : ℕ} {D : Type*} [Category D] {U : D ⥤ SmoothMfld n}
  [∀ X Y : D, TopologicalSpace (X ⟶ Y)] {C : Type*} [Category C] [MonoidalCategory C]
  [SymmetricCategory C] (A : IsotopyDiscAlgebra U C)

/-- The unit is one from the right too. -/
theorem mul_unit {X Z : D} (e : X ⟶ Z) (hX : IsEmpty (U.obj X).carrier)
    (he : IsotopyDiscAlgebra.IsDisjointCover U (𝟙 Z) e) :
    (A.toFunctor.obj Z ◁ A.unit X hX) ≫ A.mul (𝟙 Z) e he = (ρ_ _).hom := by
  rw [← A.mul_comm (𝟙 Z) e he ((isDisjointCover_comm U _ _).1 he),
    BraidedCategory.braiding_naturality_right_assoc, A.unit_mul, braiding_leftUnitor]

/-- The unit is natural: the maps between empty manifolds keep it. -/
theorem unit_map {X X' : D} (a : X ⟶ X') (hX : IsEmpty (U.obj X).carrier)
    (hX' : IsEmpty (U.obj X').carrier) : A.unit X hX ≫ A.toFunctor.map a = A.unit X' hX' := by
  have ha := isDisjointCover_of_isEmpty U a hX
  have h1 := isDisjointCover_of_isEmpty U (𝟙 X') hX'
  have := A.isIso_mul _ _ h1
  have := A.isIso_unit X' hX'
  have h2 : (A.unit X hX ≫ A.toFunctor.map a) ▷ A.toFunctor.obj X' =
      A.unit X' hX' ▷ A.toFunctor.obj X' := by
    rw [← cancel_mono (A.mul _ _ h1), A.unit_mul, ← A.unit_mul a hX ha, comp_whiskerRight,
      Category.assoc]
    have := A.mul_natural a (𝟙 X') (𝟙 X') (𝟙 X') ha h1 a (𝟙 X') (𝟙 X') (by simp) (by simp)
    rw [A.toFunctor.map_id, Category.comp_id, tensorHom_id] at this
    rw [this]
  have h3 : (A.unit X hX ≫ A.toFunctor.map a) ▷ 𝟙_ C = A.unit X' hX' ▷ 𝟙_ C := by
    rw [← cancel_mono (A.toFunctor.obj X' ◁ A.unit X' hX'), ← whisker_exchange,
      ← whisker_exchange, h2]
  exact (cancel_mono (ρ_ _).inv).1 (by simpa using h3)

end Units

end IsotopyDiscAlgebra.Sanity

namespace SmoothMfld.Sanity

open CategoryTheory Manifold Topology
open scoped ContDiff

variable {n : ℕ}

/-- The Jacobian sign of the identity map is `1`. -/
theorem jacobianSign_id (M : SmoothMfld n) (x : M.carrier) :
    SmoothMfld.jacobianSign (M := M) (N := M) id x = 1 := by
  unfold SmoothMfld.jacobianSign
  erw [mfderiv_id]
  exact (congrArg _ LinearMap.det_id).trans sign_one

/-- The sign of an orientation only takes the values `1` and `-1`. -/
theorem sign_eq_one_or_neg_one {M : SmoothMfld n} (o : SmoothMfld.Orientation M)
    (x : M.carrier) : o.sign x = 1 ∨ o.sign x = -1 := by
  have h := o.sign_ne_zero x
  cases hs : o.sign x
  · exact (h hs).elim
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- On `ℝⁿ` the sign of an orientation is the same at all points: the identity chart has
Jacobian sign `1` and `ℝⁿ` is connected. -/
theorem sign_eq_sign_of_euclidean (o : SmoothMfld.Orientation (SmoothMfld.euclidean n))
    (x y : EuclideanSpace ℝ (Fin n)) : o.sign x = o.sign y := by
  have h := (o.isLocallyConstant (𝟙 (SmoothMfld.euclidean n))).apply_eq_of_preconnectedSpace x y
  have hx : SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) (N := SmoothMfld.euclidean n)
      (⇑(𝟙 (SmoothMfld.euclidean n))) x = 1 := jacobianSign_id (SmoothMfld.euclidean n) x
  have hy : SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) (N := SmoothMfld.euclidean n)
      (⇑(𝟙 (SmoothMfld.euclidean n))) y = 1 := jacobianSign_id (SmoothMfld.euclidean n) y
  simp only [hx, hy, mul_one] at h
  exact h

/-- `ℝⁿ` has exactly two orientations: the sign is constantly `1` or constantly `-1`. -/
theorem sign_euclidean_eq_or (o : SmoothMfld.Orientation (SmoothMfld.euclidean n)) :
    (∀ x, o.sign x = 1) ∨ ∀ x, o.sign x = -1 := by
  rcases sign_eq_one_or_neg_one o 0 with h | h
  · exact Or.inl fun x => (sign_eq_sign_of_euclidean o x 0).trans h
  · exact Or.inr fun x => (sign_eq_sign_of_euclidean o x 0).trans h

/-- A sign field that changes sign is not an orientation of `ℝⁿ`. -/
theorem not_exists_orientation_sign_ne :
    ¬∃ (o : SmoothMfld.Orientation (SmoothMfld.euclidean n)) (x y : EuclideanSpace ℝ (Fin n)),
      o.sign x = 1 ∧ o.sign y = -1 := by
  rintro ⟨o, x, y, hx, hy⟩
  have h := sign_eq_sign_of_euclidean o x y
  rw [hx, hy] at h
  exact absurd h (by decide)

/-- The opposite of an orientation: the sign is reversed at every point. -/
def neg {M : SmoothMfld n} (o : SmoothMfld.Orientation M) : SmoothMfld.Orientation M where
  sign x := -o.sign x
  sign_ne_zero x := fun h => o.sign_ne_zero x (by revert h; cases o.sign x <;> decide)
  isLocallyConstant φ := by
    have h := (o.isLocallyConstant φ).comp fun s : SignType => -s
    have he : (fun y : EuclideanSpace ℝ (Fin n) => -o.sign (φ y) *
        SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) φ y) =
        (fun s : SignType => -s) ∘ fun y : EuclideanSpace ℝ (Fin n) => o.sign (φ y) *
          SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) φ y :=
      funext fun y => neg_mul _ _
    rw [he]
    exact h

/-- The standard orientation of `ℝⁿ` has sign `1`. -/
theorem sign_euclidean (x : EuclideanSpace ℝ (Fin n)) :
    (OrientedMfld.euclidean n).orientation.sign x = 1 := rfl

/-- `ℝⁿ` carries the orientation of sign `-1`, the opposite of the standard one. -/
theorem exists_orientation_sign_neg_one (n : ℕ) :
    ∃ o : SmoothMfld.Orientation (SmoothMfld.euclidean n), ∀ x, o.sign x = -1 :=
  ⟨neg (OrientedMfld.euclidean n).orientation, fun _ => by
    change -(1 : SignType) = -1
    rfl⟩

/-- The orientation of a disjoint union restricts to the given orientations of the parts. -/
theorem sum_sign_inl {M N : SmoothMfld n} (o : SmoothMfld.Orientation M)
    (o' : SmoothMfld.Orientation N) (x : M.carrier) : (o.sum o').sign (Sum.inl x) = o.sign x :=
  rfl

/-- The same on the second part. -/
theorem sum_sign_inr {M N : SmoothMfld n} (o : SmoothMfld.Orientation M)
    (o' : SmoothMfld.Orientation N) (y : N.carrier) : (o.sum o').sign (Sum.inr y) = o'.sign y :=
  rfl

/-- On a disconnected manifold the sign need not be constant: `ℝⁿ ⊔ ℝⁿ` has an orientation of
sign `1` on the first copy and `-1` on the second. -/
theorem exists_orientation_sum_mixed (n : ℕ) :
    ∃ o : SmoothMfld.Orientation ((SmoothMfld.euclidean n).sum (SmoothMfld.euclidean n)),
      (∀ x, o.sign (Sum.inl x) = 1) ∧ ∀ y, o.sign (Sum.inr y) = -1 :=
  ⟨(OrientedMfld.euclidean n).orientation.sum (neg (OrientedMfld.euclidean n).orientation),
    fun _ => rfl, fun _ => by
      change -(1 : SignType) = -1
      rfl⟩

/-- The Jacobian sign of a composite of embeddings is the product of the Jacobian signs. -/
theorem jacobianSign_comp {M N P : SmoothMfld n} (f : M ⟶ N) (g : N ⟶ P) (x : M.carrier) :
    SmoothMfld.jacobianSign (M := M) (N := P) (⇑(f ≫ g)) x =
      SmoothMfld.jacobianSign (M := N) g (f x) * SmoothMfld.jacobianSign (M := M) f x := by
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  change SmoothMfld.jacobianSign (M := M) (N := P) (g.1 ∘ f.1) x = _
  unfold SmoothMfld.jacobianSign
  erw [mfderiv_comp x (g.2.2.contMDiff.mdifferentiableAt hne)
    (f.2.2.contMDiff.mdifferentiableAt hne)]
  rw [← sign_mul]
  exact congrArg _ (LinearMap.det_comp _ _)

/-- The Jacobian sign of an embedding does not vanish. -/
theorem jacobianSign_ne_zero {M N : SmoothMfld n} (f : M ⟶ N) (x : M.carrier) :
    SmoothMfld.jacobianSign (M := M) f x ≠ 0 := by
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x :=
    ⟨_, f.2.2.mfderivToContinuousLinearEquiv_coe hne x⟩
  have h2 : (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ≠ 0 :=
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  unfold SmoothMfld.jacobianSign
  rw [← he]
  exact sign_ne_zero.2 h2

/-- An orientation pulls back along an embedding `f : M ⟶ N`: the signs `o'.sign (f x)` of an
orientation of `N`, multiplied by the Jacobian sign of `f` at `x`, are an orientation of `M`. The
Jacobian factor accounts for the preferred charts of `M` and `N` at `x` and `f x`, which `f` need
not match. -/
theorem exists_orientation_pullback {M N : SmoothMfld n} (f : M ⟶ N)
    (o' : SmoothMfld.Orientation N) :
    ∃ o : SmoothMfld.Orientation M,
      ∀ x, o.sign x = o'.sign (f x) * SmoothMfld.jacobianSign (M := M) f x :=
  ⟨⟨fun x => o'.sign (f x) * SmoothMfld.jacobianSign (M := M) f x,
    fun x => mul_ne_zero (o'.sign_ne_zero _) (jacobianSign_ne_zero f x), fun φ => by
      have h := o'.isLocallyConstant (φ ≫ f)
      have he : (fun y : EuclideanSpace ℝ (Fin n) =>
          o'.sign (f (φ y)) * SmoothMfld.jacobianSign (M := M) f (φ y) *
            SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) φ y) =
          fun y : EuclideanSpace ℝ (Fin n) => o'.sign ((φ ≫ f) y) *
            SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) (⇑(φ ≫ f)) y :=
        funext fun y => by
          rw [jacobianSign_comp, mul_assoc]
          rfl
      rw [he]
      exact h⟩, fun _ => rfl⟩

/-- The identity map from the two-chart line to the standard line has Jacobian sign `1` where
the preferred chart is the identity and `-1` where it is the reflection. -/
theorem jacobianSign_twoChartLineToEuclidean (x : TwoChartLine) :
    SmoothMfld.jacobianSign (M := SmoothMfld.twoChartLine) (N := SmoothMfld.euclidean 1)
      SmoothMfld.twoChartLineToEuclidean x = if x.coord < 0 then 1 else -1 := by
  refine (congrArg SignType.sign (TwoChartLine.det_mfderiv_toEuclidean x)).trans ?_
  split_ifs <;> simp

/-- The two-chart line has an orientation, that of the standard line. Its sign is `1` where the
preferred chart is the identity and `-1` where it is the reflection, so it is not locally
constant. -/
theorem exists_orientation_twoChartLine :
    ∃ o : SmoothMfld.Orientation SmoothMfld.twoChartLine,
      ∀ x : TwoChartLine, o.sign x = if x.coord < 0 then 1 else -1 := by
  obtain ⟨o, ho⟩ := exists_orientation_pullback SmoothMfld.twoChartLineToEuclidean
    (OrientedMfld.euclidean 1).orientation
  exact ⟨o, fun x => (ho x).trans ((one_mul _).trans (jacobianSign_twoChartLineToEuclidean x))⟩

/-- Every orientation of the two-chart line changes sign where the preferred chart changes: its
signs at a point of negative coordinate and at a point of nonnegative coordinate are opposite.
In particular no orientation of the two-chart line has constant sign. -/
theorem sign_twoChartLine_eq_neg (o : SmoothMfld.Orientation SmoothMfld.twoChartLine)
    (x y : TwoChartLine) (hx : x.coord < 0) (hy : 0 ≤ y.coord) : o.sign y = -o.sign x := by
  have hJ (z : TwoChartLine) : SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 1)
      (N := SmoothMfld.twoChartLine) SmoothMfld.euclideanToTwoChartLine z =
      if z.coord < 0 then 1 else -1 := by
    have h1 := jacobianSign_comp SmoothMfld.euclideanToTwoChartLine
      SmoothMfld.twoChartLineToEuclidean z
    have h2 : SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 1) (N := SmoothMfld.euclidean 1)
        (⇑(SmoothMfld.euclideanToTwoChartLine ≫ SmoothMfld.twoChartLineToEuclidean)) z = 1 :=
      jacobianSign_id (SmoothMfld.euclidean 1) z
    rw [h2] at h1
    have h3 := jacobianSign_twoChartLineToEuclidean z
    change SmoothMfld.jacobianSign (M := SmoothMfld.twoChartLine) (N := SmoothMfld.euclidean 1)
      SmoothMfld.twoChartLineToEuclidean (SmoothMfld.euclideanToTwoChartLine z) = _ at h3
    rw [h3] at h1
    split_ifs at h1 ⊢ <;> revert h1 <;>
      generalize SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 1)
        (N := SmoothMfld.twoChartLine) SmoothMfld.euclideanToTwoChartLine z = s <;>
      cases s <;> decide
  have h := (o.isLocallyConstant SmoothMfld.euclideanToTwoChartLine).apply_eq_of_preconnectedSpace
    x y
  simp only [hJ, if_pos hx, if_neg (not_lt.2 hy)] at h
  change o.sign x * 1 = o.sign y * -1 at h
  rw [mul_one, mul_neg_one] at h
  rw [h, neg_neg]

/-- The derivatives of `id + t • h` for a smooth `h`. -/
theorem iteratedFDeriv_add_smul {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ ∞ h) (k : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ (Fin n) => y + t • h y) x =
      iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ (Fin n) => y) x +
        t • iteratedFDeriv ℝ k h x := by
  have h1 : ContDiffAt ℝ k (fun y : EuclideanSpace ℝ (Fin n) => y) x := contDiff_id.contDiffAt
  have h2 : ContDiffAt ℝ k h x := (hh.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [fun_iteratedFDeriv_add_apply h1 (h2.const_smul t), iteratedFDeriv_const_smul_apply' h2]

/-- Along the straight path `t ↦ id + t • h` from the identity of `ℝⁿ`, with `h` smooth, maps
vary continuously for the smooth compact-open topology: on a compact set every derivative of
`id + t • h` depends continuously on `t`. -/
theorem continuous_add_smul_smoothCompactOpen (n : ℕ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hh : ContDiff ℝ ∞ h) :
    @Continuous ℝ (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) _
      (SmoothMfld.smoothCompactOpen (SmoothMfld.euclidean n) (SmoothMfld.euclidean n))
      fun t x => x + t • h x := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨f, e, e', K, r, ε, hf, he, he', hK, -, -, -, rfl⟩
  obtain rfl : e = OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)) :=
    chartedSpaceSelf_atlas.1 he
  obtain rfl : e' = OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)) :=
    chartedSpaceSelf_atlas.1 he'
  have hf' : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 hf
  let F : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun k p =>
    ‖iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ (Fin n) => y) p.2 +
      p.1 • iteratedFDeriv ℝ k h p.2 - iteratedFDeriv ℝ k f p.2‖
  have hcont (k : ℕ) : Continuous (F k) := by
    have c1 : Continuous (iteratedFDeriv ℝ k fun y : EuclideanSpace ℝ (Fin n) => y) :=
      (contDiff_id (𝕜 := ℝ) (n := ∞)).continuous_iteratedFDeriv (by exact_mod_cast le_top)
    have c2 : Continuous (iteratedFDeriv ℝ k h) :=
      hh.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    have c3 : Continuous (iteratedFDeriv ℝ k f) :=
      hf'.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    exact (((c1.comp continuous_snd).add (continuous_fst.smul (c2.comp continuous_snd))).sub
      (c3.comp continuous_snd)).norm
  have hc (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)) ∘ g ∘
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) = g := rfl
  have hx (x : EuclideanSpace ℝ (Fin n)) :
      OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)) x = x := rfl
  convert_to IsOpen {t : ℝ | ∀ k ∈ Finset.range (r + 1), ∀ x ∈ K, F k (t, x) < ε} using 1
  · ext t
    constructor
    · rintro ⟨-, hg⟩ k hk x hx'
      have h5 := hg x hx' k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [hc, hc, hx, iteratedFDeriv_add_smul hh] at h5
      exact h5
    · intro hg
      refine ⟨fun x _ => Set.mem_univ _, fun x hx' k hk => ?_⟩
      have h5 := hg k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk)) x hx'
      rw [hc, hc, hx, iteratedFDeriv_add_smul hh]
      exact h5
  refine isOpen_iff_mem_nhds.2 fun t₀ ht₀ => ?_
  refine (Filter.eventually_all_finset _).2 fun k hk => ?_
  exact hK.eventually_forall_of_forall_eventually (P := fun t x => F k (t, x) < ε) fun x hx =>
    (hcont k).continuousAt.eventually_lt continuousAt_const (ht₀ k hk x hx)

/-- The difference of two derivatives of order `0` has the norm of the difference of the
values. -/
theorem norm_iteratedFDeriv_zero_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ = ‖f x - g x‖ := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Evaluation at a point is continuous for the smooth compact-open topology: maps close to
`g₀` on the compact set `{x}` to order `0` take values close to `g₀ x`. -/
theorem continuous_eval_smoothCompactOpen (M N : SmoothMfld n) (x : M.carrier) :
    @Continuous (M.carrier → N.carrier) N.carrier (SmoothMfld.smoothCompactOpen M N) _
      fun g => g x := by
  let _ : TopologicalSpace (M.carrier → N.carrier) := SmoothMfld.smoothCompactOpen M N
  refine continuous_iff_continuousAt.2 fun g₀ V hV => ?_
  obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.1 hV
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set d := chartAt (EuclideanSpace ℝ (Fin n)) (g₀ x)
  have hopen : IsOpen (d.target ∩ d.symm ⁻¹' W) := d.isOpen_inter_preimage_symm hWo
  have hmem : d (g₀ x) ∈ d.target ∩ d.symm ⁻¹' W :=
    ⟨d.map_source (mem_chart_source _ _), by
      rw [Set.mem_preimage, d.left_inv (mem_chart_source _ _)]
      exact hxW⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  have hS : IsOpen {g : M.carrier → N.carrier | Set.MapsTo g {x} d.source ∧
      ∀ y ∈ ({x} : Set M.carrier), ∀ k ≤ 0,
        ‖iteratedFDeriv ℝ k (d ∘ g ∘ c.symm) (c y) -
          iteratedFDeriv ℝ k (d ∘ (fun _ => g₀ x) ∘ c.symm) (c y)‖ < ε} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨fun _ => g₀ x, c, d, {x}, 0, ε, contMDiff_const,
      chart_mem_atlas _ _, chart_mem_atlas _ _, isCompact_singleton,
      Set.singleton_subset_iff.2 (mem_chart_source _ _), fun _ _ => mem_chart_source _ _, hε, rfl⟩
  have hx : c.symm (c x) = x := c.left_inv (mem_chart_source _ _)
  have hg₀ : g₀ ∈ {g : M.carrier → N.carrier | Set.MapsTo g {x} d.source ∧
      ∀ y ∈ ({x} : Set M.carrier), ∀ k ≤ 0,
        ‖iteratedFDeriv ℝ k (d ∘ g ∘ c.symm) (c y) -
          iteratedFDeriv ℝ k (d ∘ (fun _ => g₀ x) ∘ c.symm) (c y)‖ < ε} := by
    refine ⟨fun y hy => ?_, fun y hy k hk => ?_⟩
    · rw [Set.mem_singleton_iff.1 hy]
      exact mem_chart_source _ _
    · obtain rfl : k = 0 := Nat.le_zero.1 hk
      rw [Set.mem_singleton_iff.1 hy, norm_iteratedFDeriv_zero_sub]
      simpa only [Function.comp_apply, hx, sub_self, norm_zero] using hε
  refine Filter.mem_map.2 (Filter.mem_of_superset (hS.mem_nhds hg₀) fun g hg => hWV ?_)
  have h1 := hg.1 (Set.mem_singleton x)
  have h2 := hg.2 x (Set.mem_singleton x) 0 le_rfl
  rw [norm_iteratedFDeriv_zero_sub] at h2
  simp only [Function.comp_apply, hx] at h2
  have h3 := (hball (mem_ball_iff_norm.2 h2)).2
  rw [Set.mem_preimage, d.left_inv h1] at h3
  exact h3

/-- First derivatives are controlled by the smooth compact-open topology, which the topology
of uniform convergence on compact sets does not do: the maps of `ℝⁿ` whose derivative at `x`
is within `ε` of that of a smooth map `f` form a neighbourhood of `f`. -/
theorem fderiv_mem_nhds_smoothCompactOpen (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : ContDiff ℝ ∞ f)
    (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) |
        ‖fderiv ℝ g x - fderiv ℝ f x‖ < ε} ∈
      @nhds _ (SmoothMfld.smoothCompactOpen (SmoothMfld.euclidean n) (SmoothMfld.euclidean n))
        f := by
  let _ : TopologicalSpace (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    SmoothMfld.smoothCompactOpen (SmoothMfld.euclidean n) (SmoothMfld.euclidean n)
  set e := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))
  have hS : IsOpen {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) |
      Set.MapsTo g {x} e.source ∧ ∀ y ∈ ({x} : Set (EuclideanSpace ℝ (Fin n))), ∀ k ≤ 1,
        ‖iteratedFDeriv ℝ k (e ∘ g ∘ e.symm) (e y) -
          iteratedFDeriv ℝ k (e ∘ f ∘ e.symm) (e y)‖ < ε} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, e, e, {x}, 1, ε, contMDiff_iff_contDiff.2 hf,
      chartedSpaceSelf_atlas.2 rfl, chartedSpaceSelf_atlas.2 rfl, isCompact_singleton,
      fun _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _, hε, rfl⟩
  refine Filter.mem_of_superset (hS.mem_nhds ⟨fun _ _ => Set.mem_univ _, fun y _ k _ => ?_⟩)
    fun g hg => ?_
  · rw [sub_self, norm_zero]
    exact hε
  · have h2 : ‖iteratedFDeriv ℝ 1 g x - iteratedFDeriv ℝ 1 f x‖ < ε :=
      hg.2 x (Set.mem_singleton x) 1 le_rfl
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_) h2
    have h3 := (iteratedFDeriv ℝ 1 g x - iteratedFDeriv ℝ 1 f x).le_opNorm fun _ => v
    simpa only [sub_apply, iteratedFDeriv_one_apply, Fin.prod_univ_one] using h3

/-- Derivatives of every order are controlled by the smooth compact-open topology, uniformly on
compact sets; the weak `C¹` topology does not do so from the order `2` on, nor does the topology
of pointwise convergence of all derivatives on an infinite compact set. For every `k` and every
compact set `K` of `ℝⁿ`, the maps whose derivative of order `k` is within `ε` of that of a
smooth map `f` at all points of `K` form a neighbourhood of `f`. -/
theorem iteratedFDeriv_mem_nhds_smoothCompactOpen (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : ContDiff ℝ ∞ f)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) |
        ∀ x ∈ K, ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k f x‖ < ε} ∈
      @nhds _ (SmoothMfld.smoothCompactOpen (SmoothMfld.euclidean n) (SmoothMfld.euclidean n))
        f := by
  let _ : TopologicalSpace (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    SmoothMfld.smoothCompactOpen (SmoothMfld.euclidean n) (SmoothMfld.euclidean n)
  set e := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))
  have hS : IsOpen {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) |
      Set.MapsTo g K e.source ∧ ∀ y ∈ K, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (e ∘ g ∘ e.symm) (e y) -
          iteratedFDeriv ℝ j (e ∘ f ∘ e.symm) (e y)‖ < ε} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, e, e, K, k, ε, contMDiff_iff_contDiff.2 hf,
      chartedSpaceSelf_atlas.2 rfl, chartedSpaceSelf_atlas.2 rfl, hK,
      fun _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _, hε, rfl⟩
  refine Filter.mem_of_superset (hS.mem_nhds ⟨fun _ _ => Set.mem_univ _, fun y _ j _ => ?_⟩)
    fun g hg x hx => hg.2 x hx k le_rfl
  rw [sub_self, norm_zero]
  exact hε

/-- Closeness on the whole of `ℝⁿ⁺¹`, which is not compact, is not controlled, as it would be
by the topology of uniform convergence: the maps within distance `1` of the identity at every
point do not form a neighbourhood of the identity, since the dilations `x ↦ x + t • x` tend to
the identity as `t` tends to `0`. -/
theorem forall_norm_sub_lt_notMem_nhds_smoothCompactOpen (n : ℕ) :
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) |
        ∀ x, ‖g x - x‖ < 1} ∉
      @nhds _ (SmoothMfld.smoothCompactOpen (SmoothMfld.euclidean (n + 1))
        (SmoothMfld.euclidean (n + 1))) fun x => x := by
  intro hS
  let _ : TopologicalSpace
      (EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :=
    SmoothMfld.smoothCompactOpen (SmoothMfld.euclidean (n + 1)) (SmoothMfld.euclidean (n + 1))
  have hc : Continuous fun (t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) => x + t • x :=
    continuous_add_smul_smoothCompactOpen (n + 1) (fun x => x) contDiff_id
  have h0 : (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x) = fun x => x + (0 : ℝ) • x :=
    funext fun x => by rw [zero_smul, add_zero]
  rw [h0] at hS
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds hS)
  have ht : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have h1 := hball ht ((δ / 2)⁻¹ • EuclideanSpace.single 0 (1 : ℝ))
  rw [add_sub_cancel_left, smul_inv_smul₀ (half_pos hδ).ne', PiLp.norm_single,
    norm_one] at h1
  exact lt_irrefl _ h1

/-- The smooth compact-open topology is not discrete: the identity of `ℝⁿ⁺¹` is not an isolated
map, since the translations by `t • v` tend to it as `t` tends to `0`. -/
theorem not_isOpen_singleton_id (n : ℕ) :
    ¬@IsOpen (EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (SmoothMfld.smoothCompactOpen (SmoothMfld.euclidean (n + 1)) (SmoothMfld.euclidean (n + 1)))
      {fun x => x} := by
  intro hS
  have hc := continuous_add_smul_smoothCompactOpen (n + 1)
    (fun _ => EuclideanSpace.single 0 1) contDiff_const
  have ho := (@continuous_def ℝ (EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    _ (SmoothMfld.smoothCompactOpen (SmoothMfld.euclidean (n + 1))
      (SmoothMfld.euclidean (n + 1))) _).1 hc _ hS
  have h0 : (0 : ℝ) ∈ (fun (t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) =>
      x + t • EuclideanSpace.single 0 (1 : ℝ)) ⁻¹' {fun x => x} := funext fun x => by
    change x + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) = x
    rw [zero_smul, add_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho 0 h0
  have ht : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have h1 : (0 : EuclideanSpace ℝ (Fin (n + 1))) + (δ / 2) • EuclideanSpace.single 0 (1 : ℝ) = 0 :=
    congrFun (hball ht) 0
  rw [zero_add] at h1
  have h2 : ‖(δ / 2) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 0 := by
    rw [h1, norm_zero]
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (half_pos hδ)] at h2
  exact (half_pos hδ).ne' h2

/-- On `ℝⁿ` the Jacobian sign is the sign of the determinant of the usual derivative. -/
theorem jacobianSign_euclidean (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) (N := SmoothMfld.euclidean n) f x =
      SignType.sign (LinearMap.det
        (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) := by
  unfold SmoothMfld.jacobianSign
  rw [mfderiv_eq_fderiv]
  rfl

/-- A translation of `ℝⁿ` has Jacobian sign `1`. -/
theorem jacobianSign_add_const (v x : EuclideanSpace ℝ (Fin n)) :
    SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) (N := SmoothMfld.euclidean n)
      (fun y => y + v) x = 1 := by
  rw [jacobianSign_euclidean, fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.coe_id,
    LinearMap.det_id, sign_one]

/-- The point reflection of `ℝⁿ` has Jacobian sign `(-1) ^ n`. -/
theorem jacobianSign_neg (x : EuclideanSpace ℝ (Fin n)) :
    SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) (N := SmoothMfld.euclidean n)
      (fun y => -y) x = (-1) ^ n := by
  have h : (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => -y) x :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (-1 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
    rw [fderiv_fun_neg, fderiv_fun_id]
    ext v
    simp
  rw [jacobianSign_euclidean, h, LinearMap.det_smul, LinearMap.det_id, mul_one,
    finrank_euclideanSpace_fin, sign_pow]
  congr 1
  rw [Left.sign_neg, sign_one]

/-- The translation by `v` as a diffeomorphism of `ℝⁿ`. -/
noncomputable def translateDiffeomorph (v : EuclideanSpace ℝ (Fin n)) :
    Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ∞ where
  toEquiv := Equiv.addRight v
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)
  contMDiff_invFun := contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)

/-- The translation by `v`, an orientation-preserving embedding of `ℝⁿ` into itself. -/
noncomputable def translate (v : EuclideanSpace ℝ (Fin n)) :
    OrientedMfld.euclidean n ⟶ OrientedMfld.euclidean n :=
  ⟨SmoothMfld.homMk (M := SmoothMfld.euclidean n) (N := SmoothMfld.euclidean n)
    (fun x : EuclideanSpace ℝ (Fin n) => x + v) (Homeomorph.addRight v).isOpenEmbedding
    (translateDiffeomorph v).isLocalDiffeomorph, fun (x : EuclideanSpace ℝ (Fin n)) => by
      change (1 : SignType) = 1 * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n)
        (N := SmoothMfld.euclidean n) (fun y : EuclideanSpace ℝ (Fin n) => y + v) x
      rw [jacobianSign_add_const, mul_one]⟩

/-- The point reflection as a diffeomorphism of `ℝⁿ`. -/
noncomputable def negDiffeomorph (n : ℕ) :
    Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ∞ where
  toEquiv := Equiv.neg (EuclideanSpace ℝ (Fin n))
  contMDiff_toFun := contMDiff_iff_contDiff.2 contDiff_neg
  contMDiff_invFun := contMDiff_iff_contDiff.2 contDiff_neg

/-- The point reflection `x ↦ -x` is an embedding of `ℝⁿ` into itself for every `n`. -/
theorem exists_hom_neg (n : ℕ) :
    ∃ f : SmoothMfld.euclidean n ⟶ SmoothMfld.euclidean n, ∀ x, f x = -x :=
  ⟨SmoothMfld.homMk (fun x => -x) (Homeomorph.neg (EuclideanSpace ℝ (Fin n))).isOpenEmbedding
    (negDiffeomorph n).isLocalDiffeomorph, fun _ => rfl⟩

/-- The space `Emb^or(ℝⁿ, ℝⁿ)` contains the translations. -/
theorem exists_embedding_add_const (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ f : OrientedMfld.embeddingSpace (OrientedMfld.euclidean n) (OrientedMfld.euclidean n),
      ∀ x : EuclideanSpace ℝ (Fin n), (f.1 x : EuclideanSpace ℝ (Fin n)) = x + v :=
  ⟨translate v, fun _ => rfl⟩

/-- The point reflection `x ↦ -x` of `ℝⁿ` lies in `Emb^or(ℝⁿ, ℝⁿ)` exactly when `n` is even: in
odd dimensions it reverses the orientation. -/
theorem exists_embedding_neg_iff (n : ℕ) :
    (∃ f : OrientedMfld.embeddingSpace (OrientedMfld.euclidean n) (OrientedMfld.euclidean n),
      ∀ x : EuclideanSpace ℝ (Fin n), (f.1 x : EuclideanSpace ℝ (Fin n)) = -x) ↔ Even n := by
  have hne : (-1 : SignType) ≠ 1 := by decide
  constructor
  · rintro ⟨f, hf⟩
    have h1 : (1 : SignType) = 1 * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n)
        (N := SmoothMfld.euclidean n)
        (⇑f.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (0 : EuclideanSpace ℝ (Fin n)) := f.2 (0 : EuclideanSpace ℝ (Fin n))
    have h2 : @Eq (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (⇑f.1)
        (fun y : EuclideanSpace ℝ (Fin n) => -y) := funext hf
    have h3 : (1 : SignType) = 1 * (-1) ^ n :=
      h1.trans (congrArg (fun g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) =>
          1 * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n)
            (N := SmoothMfld.euclidean n) g (0 : EuclideanSpace ℝ (Fin n))) h2 |>.trans
        (congrArg (fun s : SignType => 1 * s) (jacobianSign_neg (0 : EuclideanSpace ℝ (Fin n)))))
    rw [one_mul] at h3
    exact (neg_one_pow_eq_one_iff_even hne).1 h3.symm
  · intro hn
    refine ⟨⟨SmoothMfld.homMk (M := SmoothMfld.euclidean n) (N := SmoothMfld.euclidean n)
      (fun x : EuclideanSpace ℝ (Fin n) => -x)
      (Homeomorph.neg (EuclideanSpace ℝ (Fin n))).isOpenEmbedding
      (negDiffeomorph n).isLocalDiffeomorph, fun (x : EuclideanSpace ℝ (Fin n)) => ?_⟩,
      fun _ => rfl⟩
    change (1 : SignType) = 1 * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n)
      (N := SmoothMfld.euclidean n) (fun y : EuclideanSpace ℝ (Fin n) => -y) x
    rw [jacobianSign_neg, one_mul, (neg_one_pow_eq_one_iff_even hne).2 hn]

/-- The reflection of the line is not an orientation-preserving embedding. -/
theorem not_exists_embedding_neg_one :
    ¬∃ f : OrientedMfld.embeddingSpace (OrientedMfld.euclidean 1) (OrientedMfld.euclidean 1),
      ∀ x : EuclideanSpace ℝ (Fin 1), (f.1 x : EuclideanSpace ℝ (Fin 1)) = -x :=
  fun h => absurd ((exists_embedding_neg_iff 1).1 h) (by decide)

/-- The Jacobian enters the orientation condition: the reflection `x ↦ -x` of the line reverses
the orientation, so it is a point of `Emb^or(ℝ, N)` when `N` is the line with an orientation of
sign `-1` everywhere, and this space is not empty. -/
theorem nonempty_embeddingSpace_euclidean_of_sign_eq_neg_one
    (o : SmoothMfld.Orientation (SmoothMfld.euclidean 1))
    (h : ∀ y : EuclideanSpace ℝ (Fin 1), o.sign y = -1) :
    Nonempty (OrientedMfld.embeddingSpace (OrientedMfld.euclidean 1)
      ⟨SmoothMfld.euclidean 1, o⟩) :=
  ⟨⟨SmoothMfld.homMk (M := SmoothMfld.euclidean 1) (N := SmoothMfld.euclidean 1)
      (fun x : EuclideanSpace ℝ (Fin 1) => -x)
      (Homeomorph.neg (EuclideanSpace ℝ (Fin 1))).isOpenEmbedding
      (negDiffeomorph 1).isLocalDiffeomorph, fun (x : EuclideanSpace ℝ (Fin 1)) => by
    change o.sign (-x) = 1 * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 1)
      (N := SmoothMfld.euclidean 1) (fun y : EuclideanSpace ℝ (Fin 1) => -y) x
    rw [h, jacobianSign_neg, one_mul, pow_one]⟩⟩

/-- The space `Emb^or(M, N)` carries the topology induced from the smooth compact-open topology
on maps. -/
theorem isInducing_embeddingSpace (M N : OrientedMfld n) :
    @Topology.IsInducing (OrientedMfld.embeddingSpace M N) (M.carrier → N.carrier) _
      (SmoothMfld.smoothCompactOpen M.toSmoothMfld N.toSmoothMfld) fun f => ⇑f.1 :=
  @Topology.IsInducing.mk _ _ _ (SmoothMfld.smoothCompactOpen M.toSmoothMfld N.toSmoothMfld) _ rfl

/-- Evaluation at a point is continuous on `Emb^or(M, N)`. -/
theorem continuous_eval_embeddingSpace (n : ℕ) (M N : OrientedMfld n) (x : M.carrier) :
    Continuous fun f : OrientedMfld.embeddingSpace M N => f.1 x :=
  @Continuous.comp _ _ _ _ (SmoothMfld.smoothCompactOpen M.toSmoothMfld N.toSmoothMfld) _ _ _
    (continuous_eval_smoothCompactOpen M.toSmoothMfld N.toSmoothMfld x)
    (continuous_induced_dom (t := SmoothMfld.smoothCompactOpen M.toSmoothMfld N.toSmoothMfld))

/-- The space `Emb^or(M, N)` is Hausdorff: two embeddings differ at some point, and evaluation
there separates them. -/
theorem t2Space_embeddingSpace (M N : OrientedMfld n) :
    T2Space (OrientedMfld.embeddingSpace M N) := by
  refine ⟨fun f g hfg => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, f.1 x ≠ g.1 x := by
    by_contra h
    exact hfg (Subtype.ext (SmoothMfld.hom_ext fun x => not_not.1 fun hx => h ⟨x, hx⟩))
  obtain ⟨U, V, hU, hV, hfU, hgV, hUV⟩ := t2_separation hx
  exact ⟨_, _, hU.preimage (continuous_eval_embeddingSpace n M N x),
    hV.preimage (continuous_eval_embeddingSpace n M N x), hfU, hgV, hUV.preimage _⟩

/-- A 1-morphism of `Emb^or(ℝⁿ, ℝⁿ)`: the translations by `t • v` form a continuous path of
orientation-preserving embeddings, an isotopy from the identity to the translation by `v`. -/
theorem exists_continuous_path_add_smul (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ γ : ℝ → OrientedMfld.embeddingSpace (OrientedMfld.euclidean n) (OrientedMfld.euclidean n),
      Continuous γ ∧ ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
        ((γ t).1 x : EuclideanSpace ℝ (Fin n)) = x + t • v :=
  ⟨fun t => translate (t • v), continuous_induced_rng.2
    (continuous_add_smul_smoothCompactOpen n (fun _ => v) contDiff_const), fun _ _ => rfl⟩

/-- The standard orientation of the vector space `ℝⁿ`, that of the standard basis: the value of
`Manifold.Orientation.euclidean n` at every point. -/
noncomputable def stdOrientation (n : ℕ) :
    _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
  (Manifold.Orientation.euclidean n).toFun 0

open scoped Classical in
/-- The sign against the preferred charts of an orientation `O` of the tangent spaces of `M`, in
the sense of `Manifold.Orientation`: `1` at the points `x` where `O`, read in the preferred chart
at `x`, is the standard orientation of `ℝⁿ`, and `-1` at the others. -/
noncomputable def tangentSign {M : SmoothMfld n}
    (O : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) (x : M.carrier) :
    SignType :=
  if O.toFun x = stdOrientation n then 1 else -1

/-- A map preserves orientations of the tangent spaces at a point exactly when the signs of the
two orientations against the preferred charts differ by the Jacobian sign of the map. -/
theorem preservesAt_iff_tangentSign {M N : SmoothMfld n}
    (O : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier)
    (O' : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier)
    (f : M.carrier → N.carrier) (x : M.carrier) :
    O.PreservesAt O' f x ↔
      tangentSign O' (f x) = tangentSign O x * SmoothMfld.jacobianSign f x :=
  Manifold.carriesOrientation_iff_sign_det (stdOrientation n) (O.toFun x) (O'.toFun (f x))
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x)

/-- Reversing an orientation of the tangent spaces changes its sign against the preferred
charts. -/
theorem tangentSign_neg {M : SmoothMfld n}
    (O : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) (x : M.carrier) :
    tangentSign (-O) x = -tangentSign O x :=
  Manifold.ite_neg_eq_orientation (stdOrientation n) (O.toFun x)

/-- The standard orientation of the tangent spaces of `ℝⁿ` has sign `1` everywhere. -/
theorem tangentSign_euclidean (x : EuclideanSpace ℝ (Fin n)) :
    tangentSign (M := SmoothMfld.euclidean n) (Manifold.Orientation.euclidean n) x = 1 :=
  if_pos rfl

/-- The link with `Manifold.Orientation`, an orientation of every tangent space that is locally
constant in charts: each such orientation `O` of `M` gives an orientation in the present sense,
whose sign is the sign of `O` against the preferred charts. -/
theorem exists_orientation_sign_eq_tangentSign (M : SmoothMfld n)
    (O : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) :
    ∃ o : SmoothMfld.Orientation M, ∀ x, o.sign x = tangentSign O x := by
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  have hpm (O' : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) (x : M.carrier) :
      tangentSign O' x = 1 ∨ tangentSign O' x = -1 := by
    unfold tangentSign
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  refine ⟨⟨tangentSign O, fun x => by rcases hpm O x with h | h <;> rw [h] <;> decide,
    fun φ => ?_⟩, fun _ => rfl⟩
  have key (O' : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier)
      (y : EuclideanSpace ℝ (Fin n))
      (h : (Manifold.Orientation.euclidean n).PreservesAt O' φ y) :
      tangentSign O' (φ y) * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) φ y = 1 := by
    have h1 := (preservesAt_iff_tangentSign (M := SmoothMfld.euclidean n)
      (Manifold.Orientation.euclidean n) O' φ y).1 h
    rw [tangentSign_euclidean, one_mul] at h1
    rw [← h1]
    rcases hpm O' (φ y) with h2 | h2 <;> rw [h2] <;> decide
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y₀ => ?_
  have hφ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 φ y₀ :=
    (φ.2.2.contMDiff.of_le (mod_cast le_top)).contMDiffAt
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ y₀) := by
    have h := (φ.2.2.mfderivToContinuousLinearEquiv hne y₀).bijective
    change Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ.1 y₀)
    rwa [← φ.2.2.mfderivToContinuousLinearEquiv_coe hne y₀]
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean n) O hbij
    with h | h
  · filter_upwards [h.eventually hφ] with y hy
    rw [key O y hy, key O y₀ h]
  · filter_upwards [h.eventually hφ] with y hy
    have h1 := key (-O) y hy
    have h2 := key (-O) y₀ h
    rw [tangentSign_neg, neg_mul, neg_eq_iff_eq_neg] at h1 h2
    rw [h1, h2]

/-- The link with `Manifold.Orientation`, conversely: every orientation in the present sense is
the sign against the preferred charts of an orientation of the tangent spaces. -/
theorem exists_tangentSign_eq_sign (M : SmoothMfld n) (o : SmoothMfld.Orientation M) :
    ∃ O : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier,
      ∀ x, tangentSign O x = o.sign x := by
  classical
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  have hstd : -stdOrientation n ≠ stdOrientation n := fun h =>
    Module.Ray.ne_neg_self (stdOrientation n) h.symm
  let w : M.carrier → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) := fun x =>
    if o.sign x = 1 then stdOrientation n else -stdOrientation n
  have hσ (x : M.carrier) : (if w x = stdOrientation n then (1 : SignType) else -1) = o.sign x := by
    have h0 := o.sign_ne_zero x
    by_cases h1 : o.sign x = 1
    · simp only [w, if_pos h1, if_true]
      exact h1.symm
    · simp only [w, if_neg h1, if_neg hstd]
      revert h0 h1
      generalize o.sign x = s
      cases s <;> decide
  refine ⟨⟨w, fun x₀ => ?_⟩, hσ⟩
  obtain ⟨i, hi, hinj, rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin n)) x₀
  have hopen : Topology.IsOpenEmbedding i :=
    .of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj hi.isOpenMap
  let φ : SmoothMfld.euclidean n ⟶ M := SmoothMfld.homMk i hopen hi
  have hconst (y : EuclideanSpace ℝ (Fin n)) :
      o.sign (i y) * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) i y =
        o.sign (i 0) * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) i 0 :=
    (o.isLocallyConstant φ).apply_eq_of_preconnectedSpace y 0
  have hJ (y : EuclideanSpace ℝ (Fin n)) :
      SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) (N := M) i y ≠ 0 :=
    jacobianSign_ne_zero φ y
  -- the ball chart read in the preferred chart at its centre
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (i 0)
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := e ∘ i
  have hV : IsOpen (i ⁻¹' e.source) := e.open_source.preimage hi.contMDiff.continuous
  have h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ i ⁻¹' e.source := mem_chart_source _ (i 0)
  have hchain (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ i ⁻¹' e.source) :
      fderiv ℝ g y = (tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (i y) (i 0) (i y)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) i y) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e (i y) :=
      mdifferentiableAt_atlas (chart_mem_atlas _ (i 0)) hy
    have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) i y := hi.contMDiff.mdifferentiableAt hne
    have h3 := mfderiv_comp y h1 h2
    rw [mfderiv_chartAt_eq_tangentCoordChange hy] at h3
    exact mfderiv_eq_fderiv.symm.trans h3
  have hg : ContDiffOn ℝ ∞ g (i ⁻¹' e.source) := by
    have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e
        e.source := contMDiffOn_chart
    exact contMDiffOn_iff_contDiffOn.1 (h1.comp hi.contMDiff.contMDiffOn fun y hy => hy)
  have hfd : ContinuousAt (fderiv ℝ g) 0 :=
    (hg.continuousOn_fderiv_of_isOpen hV (mod_cast le_top)).continuousAt (hV.mem_nhds h0V)
  -- the determinant of the derivative of `g`
  have hdet (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ i ⁻¹' e.source) :
      SignType.sign (fderiv ℝ g y).det =
        SignType.sign (tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (i y) (i 0) (i y)).det *
          SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) (N := M) i y := by
    rw [hchain y hy]
    unfold SmoothMfld.jacobianSign
    rw [← sign_mul]
    exact congrArg _ (LinearMap.det_comp _ _)
  have hid : tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (i 0) (i 0) (i 0) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source (i 0))
  have hD0 : SignType.sign (fderiv ℝ g 0).det =
      SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) (N := M) i 0 := by
    rw [hdet 0 h0V, hid]
    have h1 : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = 1 := LinearMap.det_id
    rw [h1, sign_one, one_mul]
  have hcont : ContinuousAt (fun y => SignType.sign (fderiv ℝ g y).det) 0 :=
    (continuousAt_sign_of_ne_zero (fun h => hJ 0 (by rw [← hD0, h, sign_zero]))).comp
      (ContinuousLinearMap.continuous_det.continuousAt.comp hfd)
  have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      SignType.sign (fderiv ℝ g y).det = SignType.sign (fderiv ℝ g 0).det :=
    hcont (by rw [nhds_discrete]; exact Set.mem_singleton _)
  have hfinal : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ∃ A : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (i y) ≃ₗ[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (i 0),
        (∀ v, A v = tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (i y) (i 0) (i y) v) ∧
          _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) A (w (i y)) =
            w (i 0) := by
    filter_upwards [hev, hV.mem_nhds h0V] with y hy hyV
    have h1 := hdet y hyV
    rw [hy, hD0] at h1
    have hC : Manifold.CarriesOrientation (w (i y)) (w (i 0))
        (tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (i y) (i 0) (i y)) := by
      refine (Manifold.carriesOrientation_iff_sign_det (stdOrientation n) _ _ _).2 ?_
      rw [hσ, hσ]
      have h2 := hconst y
      have h3 := hJ y
      have h4 := hJ 0
      have h5 := o.sign_ne_zero (i y)
      have h6 := o.sign_ne_zero (i 0)
      change o.sign (i 0) = o.sign (i y) * SignType.sign
        (tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (i y) (i 0) (i y)).det
      revert h1 h2 h3 h4 h5 h6
      generalize SignType.sign
        (tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (i y) (i 0) (i y)).det = t
      generalize SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) (N := M) i 0 = p
      generalize SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) (N := M) i y = q
      generalize o.sign (i 0) = a
      generalize o.sign (i y) = b
      revert t p q a b
      decide
    obtain ⟨A, hA, h⟩ := hC
    exact ⟨A, hA, (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans h⟩
  rw [← hopen.map_nhds_eq 0]
  exact Filter.eventually_map.2 hfinal

/-- An orientation of the tangent spaces is determined by its sign against the preferred
charts. -/
theorem eq_of_tangentSign_eq {M : SmoothMfld n}
    {O O' : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier}
    (h : ∀ x, tangentSign O x = tangentSign O' x) : O = O' := by
  obtain ⟨t, c⟩ := O
  obtain ⟨t', c'⟩ := O'
  have ht : t = t' := funext fun x =>
    Manifold.eq_of_ite_orientation_eq (stdOrientation n) (t x) (t' x) (h x)
  subst ht
  rfl

/-- The orientations in the present sense are the orientations of the tangent spaces in the sense
of `Manifold.Orientation`: taking the sign against the preferred charts is a bijection from the
latter to the former. -/
theorem exists_equiv_sign_eq_tangentSign (M : SmoothMfld n) :
    ∃ e : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier ≃
        SmoothMfld.Orientation M, ∀ O x, (e O).sign x = tangentSign O x := by
  choose F hF using exists_orientation_sign_eq_tangentSign M
  refine ⟨Equiv.ofBijective F ⟨fun O O' h => eq_of_tangentSign_eq fun x => by
    rw [← hF, ← hF, h], fun o => ?_⟩, hF⟩
  obtain ⟨O, hO⟩ := exists_tangentSign_eq_sign M o
  refine ⟨O, ?_⟩
  have h : (F O).sign = o.sign := funext fun x => (hF O x).trans (hO x)
  generalize F O = o' at h
  obtain ⟨s, h1, h2⟩ := o
  obtain ⟨s', h1', h2'⟩ := o'
  cases h
  rfl

/-- With the orientations linked in this way, a smooth open embedding underlies a morphism of
oriented manifolds exactly when it preserves the orientations of the tangent spaces, in the sense
of `Manifold.Orientation.Preserves`. -/
theorem exists_hom_iff_preserves {M N : OrientedMfld n}
    (O : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier)
    (O' : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier)
    (hO : ∀ x, M.orientation.sign x = tangentSign O x)
    (hO' : ∀ x, N.orientation.sign x = tangentSign O' x)
    (f : M.toSmoothMfld ⟶ N.toSmoothMfld) :
    (∃ g : M ⟶ N, g.1 = f) ↔ O.Preserves O' f := by
  constructor
  · rintro ⟨g, rfl⟩ x
    refine (preservesAt_iff_tangentSign O O' g.1 x).2 ?_
    rw [← hO, ← hO']
    exact g.2 x
  · intro h
    refine ⟨⟨f, fun x => ?_⟩, rfl⟩
    rw [hO, hO']
    exact (preservesAt_iff_tangentSign O O' f x).1 (h x)

end SmoothMfld.Sanity

namespace OrientedMfld.Sanity

open CategoryTheory MonoidalCategory Manifold Topology
open scoped ContDiff

variable {n : ℕ}

/-- The oriented manifold `M` with the opposite orientation. -/
def reverse (M : OrientedMfld n) : OrientedMfld n :=
  ⟨M.toSmoothMfld, SmoothMfld.Sanity.neg M.orientation⟩

/-- Reversing the orientation changes the sign at every point and keeps the manifold. -/
theorem sign_reverse (M : OrientedMfld n) (x : M.carrier) :
    (reverse M).orientation.sign x = -M.orientation.sign x :=
  rfl

/-- An oriented manifold need not carry the orientation of its preferred charts: on the reversed
`ℝⁿ` the sign is `-1`. -/
theorem exists_sign_neg_one (n : ℕ) :
    ∃ (M : OrientedMfld n) (x : M.carrier), M.orientation.sign x = -1 :=
  ⟨reverse (OrientedMfld.euclidean n), (0 : EuclideanSpace ℝ (Fin n)), by
    change -(1 : SignType) = -1
    rfl⟩

/-- The two orientations of `ℝⁿ` give two different objects over the same manifold. -/
theorem reverse_euclidean_ne (n : ℕ) :
    reverse (OrientedMfld.euclidean n) ≠ OrientedMfld.euclidean n := fun h => by
  have key : ∀ M : OrientedMfld n, M = OrientedMfld.euclidean n →
      ∀ x : M.carrier, M.orientation.sign x = 1 := by
    rintro _ rfl x
    rfl
  have h1 : (-(1 : SignType)) = 1 := key _ h (0 : EuclideanSpace ℝ (Fin n))
  exact absurd h1 (by decide)

/-- The sign of an oriented manifold is read against the preferred charts and need not be
constant on a connected manifold: the two-chart line with the orientation of the standard line
is isomorphic to the standard line as an oriented manifold, and its sign takes both values. -/
theorem exists_iso_euclidean_sign_ne :
    ∃ M : OrientedMfld 1, Nonempty (M ≅ OrientedMfld.euclidean 1) ∧
      ∃ x y : M.carrier, M.orientation.sign x ≠ M.orientation.sign y := by
  obtain ⟨o, ho⟩ := SmoothMfld.Sanity.exists_orientation_twoChartLine
  refine ⟨⟨SmoothMfld.twoChartLine, o⟩, ⟨OrientedMfld.isoMk
    (SmoothMfld.isoOfDiffeomorph (M := SmoothMfld.twoChartLine) (N := SmoothMfld.euclidean 1)
      TwoChartLine.toEuclidean) fun x => ?_⟩,
    TwoChartLine.ofCoord (-1), TwoChartLine.ofCoord 1, ?_⟩
  · refine (?_ : (1 : SignType) = _).trans (congrArg₂ (· * ·) (ho x).symm
      (SmoothMfld.Sanity.jacobianSign_twoChartLineToEuclidean x).symm)
    split_ifs <;> decide
  · rw [ho, ho, TwoChartLine.coord_ofCoord, TwoChartLine.coord_ofCoord, if_pos (by norm_num),
      if_neg (by norm_num)]
    decide

/-- Morphisms preserve the orientation: the identity map of `ℝⁿ` is not a morphism from `ℝⁿ` to
the reversed `ℝⁿ`. -/
theorem not_exists_hom_reverse_id (n : ℕ) :
    ¬∃ f : OrientedMfld.euclidean n ⟶ reverse (OrientedMfld.euclidean n),
      ∀ x : EuclideanSpace ℝ (Fin n), (f.1 x : EuclideanSpace ℝ (Fin n)) = x := by
  rintro ⟨f, hf⟩
  have h1 : (-(1 : SignType)) = 1 * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n)
      (N := SmoothMfld.euclidean n)
      (⇑f.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (0 : EuclideanSpace ℝ (Fin n)) := f.2 (0 : EuclideanSpace ℝ (Fin n))
  have h2 : @Eq (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (⇑f.1) id := funext hf
  have h3 : (-(1 : SignType)) = 1 * 1 :=
    h1.trans (congrArg (fun g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) =>
      1 * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n)
        (N := SmoothMfld.euclidean n) g (0 : EuclideanSpace ℝ (Fin n))) h2 |>.trans
      (congrArg (fun s : SignType => 1 * s)
        (SmoothMfld.Sanity.jacobianSign_id (SmoothMfld.euclidean n)
          (0 : EuclideanSpace ℝ (Fin n)))))
  exact absurd h3 (by decide)

/-- The empty embedding of the empty manifold in an oriented manifold. -/
noncomputable def emptyHom (M : OrientedMfld n) : 𝟙_ (OrientedMfld n) ⟶ M :=
  have : IsEmpty (SmoothMfld.empty n).carrier := inferInstanceAs (IsEmpty Empty)
  ⟨SmoothMfld.homMk (M := SmoothMfld.empty n) (fun x => isEmptyElim x) (.of_isEmpty _)
    fun x => isEmptyElim x, fun x => isEmptyElim (α := (SmoothMfld.empty n).carrier) x⟩

/-- `Emb^or(∅, M)` is a point: the empty manifold embeds in every oriented manifold, in exactly
one way. -/
theorem nonempty_unique_embeddingSpace_unit (M : OrientedMfld n) :
    Nonempty (Unique (OrientedMfld.embeddingSpace (𝟙_ (OrientedMfld n)) M)) :=
  ⟨⟨⟨emptyHom M⟩, fun _ => Subtype.ext (SmoothMfld.hom_ext fun x => Empty.elim x)⟩⟩

/-- `Emb^or(ℝⁿ, ∅)` is empty: the source comes first, and a manifold with a point does not embed
in the empty manifold. -/
theorem isEmpty_embeddingSpace_euclidean_unit (n : ℕ) :
    IsEmpty (OrientedMfld.embeddingSpace (OrientedMfld.euclidean n) (𝟙_ (OrientedMfld n))) :=
  ⟨fun f => Empty.elim (f.1 (0 : EuclideanSpace ℝ (Fin n)))⟩

/-- The points of `Emb^or` are embeddings, not merely local diffeomorphisms that preserve the
orientations: the fold map `ℝⁿ ⊔ ℝⁿ → ℝⁿ`, the identity on each copy of `ℝⁿ`, is not injective
and is not a point of `Emb^or(ℝⁿ ⊔ ℝⁿ, ℝⁿ)`. -/
theorem not_exists_embedding_fold (n : ℕ) :
    ¬∃ f : OrientedMfld.embeddingSpace (OrientedMfld.euclidean n ⊗ OrientedMfld.euclidean n)
        (OrientedMfld.euclidean n),
      (∀ x : EuclideanSpace ℝ (Fin n), (f.1 (Sum.inl x :
        (OrientedMfld.euclidean n ⊗ OrientedMfld.euclidean n).carrier) :
          EuclideanSpace ℝ (Fin n)) = x) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), (f.1 (Sum.inr x :
          (OrientedMfld.euclidean n ⊗ OrientedMfld.euclidean n).carrier) :
            EuclideanSpace ℝ (Fin n)) = x := by
  rintro ⟨f, h1, h2⟩
  exact Sum.inl_ne_inr (f.1.2.1.injective ((h1 0).trans (h2 0).symm))

/-- Two points do not embed in one point: `Emb^or(ℝ⁰ ⊔ ℝ⁰, ℝ⁰)` is empty, although the one map
between them is a local diffeomorphism that preserves the orientations. -/
theorem isEmpty_embeddingSpace_euclidean_zero_sum :
    IsEmpty (OrientedMfld.embeddingSpace (OrientedMfld.euclidean 0 ⊗ OrientedMfld.euclidean 0)
      (OrientedMfld.euclidean 0)) :=
  ⟨fun f => Sum.inl_ne_inr (f.1.2.1.injective (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0))
    (f.1 (Sum.inl (0 : EuclideanSpace ℝ (Fin 0)) :
      (OrientedMfld.euclidean 0 ⊗ OrientedMfld.euclidean 0).carrier))
    (f.1 (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)) :
      (OrientedMfld.euclidean 0 ⊗ OrientedMfld.euclidean 0).carrier))))⟩

/-- The embeddings preserve the orientations: an orientation-preserving embedding of the point
`ℝ⁰` only meets points of sign `1`, so `Emb^or(ℝ⁰, N)` is empty when the sign of `N` is `-1`
everywhere, as it is on the point with the opposite orientation. -/
theorem isEmpty_embeddingSpace_of_sign_eq_neg_one (N : OrientedMfld 0)
    (h : ∀ y : N.carrier, N.orientation.sign y = -1) :
    IsEmpty (OrientedMfld.embeddingSpace (OrientedMfld.euclidean 0) N) := by
  refine ⟨fun f => ?_⟩
  have h1 : N.orientation.sign (f.1 (0 : EuclideanSpace ℝ (Fin 0))) =
      1 * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 0) (N := N.toSmoothMfld) f.1
        (0 : EuclideanSpace ℝ (Fin 0)) := f.2 (0 : EuclideanSpace ℝ (Fin 0))
  have h2 : SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 0) (N := N.toSmoothMfld) f.1
      (0 : EuclideanSpace ℝ (Fin 0)) = 1 := by
    unfold SmoothMfld.jacobianSign
    exact (congrArg _ (LinearMap.det_eq_one_of_subsingleton
      (M := EuclideanSpace ℝ (Fin 0)) _)).trans sign_one
  rw [h, h2] at h1
  exact absurd h1 (by decide)

/-- The source's example: `ℝⁿ` and `ℝⁿ ⊔ ℝⁿ` with the standard orientation, of sign `1` at all
points. The monoidal product is the disjoint union. -/
theorem sign_euclidean_tensor (n : ℕ)
    (p : (OrientedMfld.euclidean n ⊗ OrientedMfld.euclidean n).carrier) :
    (OrientedMfld.euclidean n ⊗ OrientedMfld.euclidean n).orientation.sign p = 1 := by
  rcases p with x | x <;> rfl

/-- The monoidal product of oriented manifolds is the disjoint union of the manifolds with the
orientation that restricts to the given ones. -/
theorem tensor_toSmoothMfld (M N : OrientedMfld n) :
    (M ⊗ N).toSmoothMfld = M.toSmoothMfld.sum N.toSmoothMfld :=
  rfl

/-- The orientation of the product is the sum of the orientations. -/
theorem tensor_orientation (M N : OrientedMfld n) :
    (M ⊗ N).orientation = M.orientation.sum N.orientation :=
  rfl

/-- The monoidal unit is the empty manifold with its orientation. -/
theorem tensorUnit_toSmoothMfld (n : ℕ) :
    (𝟙_ (OrientedMfld n)).toSmoothMfld = SmoothMfld.empty n :=
  rfl

/-- The orientation of the monoidal unit. -/
theorem tensorUnit_orientation (n : ℕ) :
    (𝟙_ (OrientedMfld n)).orientation = SmoothMfld.Orientation.empty n :=
  rfl

/-- The symmetry exchanges the two parts of a disjoint union. -/
theorem braiding_inl (M N : OrientedMfld n) (x : M.carrier) :
    ((β_ M N).hom.1 (Sum.inl x : (M ⊗ N).carrier) : (N ⊗ M).carrier) = Sum.inr x :=
  rfl

/-- The standard orientations of the two copies of `ℝⁿ` add up to the standard orientation of
`ℝⁿ ⊔ ℝⁿ`. -/
theorem sum_sign_euclidean (n : ℕ)
    (p : ((SmoothMfld.euclidean n).sum (SmoothMfld.euclidean n)).carrier) :
    ((OrientedMfld.euclidean n).orientation.sum (OrientedMfld.euclidean n).orientation).sign p =
      1 := by
  rcases p with x | x <;> rfl

/-- Two orientations of a manifold with the same signs are equal. -/
theorem orientation_ext {M : SmoothMfld n} {o o' : SmoothMfld.Orientation M}
    (h : ∀ x, o.sign x = o'.sign x) : o = o' := by
  cases o
  cases o'
  congr
  exact funext h

/-- The sum of orientations is determined by its restrictions to the two parts. -/
theorem eq_sum_iff {M N : SmoothMfld n} (o : SmoothMfld.Orientation M)
    (o' : SmoothMfld.Orientation N) (s : SmoothMfld.Orientation (M.sum N)) :
    s = o.sum o' ↔ (∀ x, s.sign (Sum.inl x) = o.sign x) ∧ ∀ y, s.sign (Sum.inr y) = o'.sign y :=
  ⟨fun h => h ▸ ⟨fun _ => rfl, fun _ => rfl⟩, fun h => orientation_ext fun p => by
    rcases p with x | y
    exacts [h.1 x, h.2 y]⟩

/-- The sum is not symmetric in the two orientations: on `ℝⁿ ⊔ ℝⁿ` the sum of the standard
and the reversed orientation differs from the sum in the other order. -/
theorem sum_neg_ne (n : ℕ) :
    (OrientedMfld.euclidean n).orientation.sum
        (SmoothMfld.Sanity.neg (OrientedMfld.euclidean n).orientation) ≠
      (SmoothMfld.Sanity.neg (OrientedMfld.euclidean n).orientation).sum
        (OrientedMfld.euclidean n).orientation := fun h => by
  have h1 : (1 : SignType) = -1 :=
    congrArg (fun o : SmoothMfld.Orientation ((SmoothMfld.euclidean n).sum
      (SmoothMfld.euclidean n)) => o.sign (Sum.inl (0 : EuclideanSpace ℝ (Fin n)))) h
  exact absurd h1 (by decide)

/-- The empty manifold has only one orientation. -/
theorem eq_empty (n : ℕ) (o : SmoothMfld.Orientation (SmoothMfld.empty n)) :
    o = SmoothMfld.Orientation.empty n :=
  orientation_ext fun x => Empty.elim x

/-- The orientation of the empty manifold is a unit for the sum: on `∅ ⊔ M` the sum restricts to
the orientation of `M`. -/
theorem empty_sum_sign {M : SmoothMfld n} (o : SmoothMfld.Orientation M) (x : M.carrier) :
    ((SmoothMfld.Orientation.empty n).sum o).sign (Sum.inr x) = o.sign x :=
  rfl

/-- The forgetful functor gives the underlying manifold: `ℝⁿ` for the oriented `ℝⁿ`. -/
theorem forget_obj_euclidean (n : ℕ) :
    (OrientedMfld.toSmooth n).obj (OrientedMfld.euclidean n) = SmoothMfld.euclidean n :=
  rfl

/-- The forgetful functor does not see the orientation. -/
theorem forget_obj_reverse (M : OrientedMfld n) :
    (OrientedMfld.toSmooth n).obj (reverse M) = (OrientedMfld.toSmooth n).obj M :=
  rfl

/-- It sends the monoidal product to the disjoint union of manifolds. -/
theorem forget_obj_tensor (M N : OrientedMfld n) :
    (OrientedMfld.toSmooth n).obj (M ⊗ N) =
      (OrientedMfld.toSmooth n).obj M ⊗ (OrientedMfld.toSmooth n).obj N :=
  rfl

/-- An orientation-preserving embedding is determined by its underlying embedding. -/
theorem forget_faithful (n : ℕ) : (OrientedMfld.toSmooth n).Faithful :=
  inferInstance

/-- Not every embedding preserves the orientation: the forgetful functor is not full, since the
reflection of the line does not come from a morphism of the oriented line. -/
theorem not_forget_full : ¬(OrientedMfld.toSmooth 1).Full := by
  intro h
  obtain ⟨g, hg⟩ := SmoothMfld.Sanity.exists_hom_neg 1
  obtain ⟨f, hf⟩ := (OrientedMfld.toSmooth 1).map_surjective
    (X := OrientedMfld.euclidean 1) (Y := OrientedMfld.euclidean 1) g
  exact SmoothMfld.Sanity.not_exists_embedding_neg_one ⟨f, fun x => by
    have h1 : f.1 = g := hf
    rw [h1]
    exact hg x⟩

/-- `ℝⁿ` is a disjoint union of discs: of the one disc `ℝⁿ`. -/
theorem isDiscUnion_euclidean (n : ℕ) : OrientedMfld.IsDiscUnion (OrientedMfld.euclidean n) :=
  (Disc.euclidean n).property

/-- The empty manifold is a disjoint union of discs: of no disc at all. -/
theorem isDiscUnion_unit (n : ℕ) : OrientedMfld.IsDiscUnion (𝟙_ (OrientedMfld n)) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, Set.eq_univ_of_forall fun y => Empty.elim y⟩

/-- The discs of a disjoint union of discs cover it, by embeddings that preserve the
orientation: in dimension zero every point of a disjoint union of discs has sign `1`, being the
image of the point `ℝ⁰`. -/
theorem sign_eq_one_of_isDiscUnion_zero {M : OrientedMfld 0} (h : OrientedMfld.IsDiscUnion M)
    (x : M.carrier) : M.orientation.sign x = 1 := by
  obtain ⟨k, ι, -, hcov⟩ := h
  have hx : x ∈ ⋃ i, Set.range (ι i).1 := hcov ▸ Set.mem_univ x
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hx
  have h1 : M.orientation.sign ((ι i).1 y) =
      1 * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 0) (N := M.toSmoothMfld) (ι i).1 y :=
    (ι i).2 y
  have h2 : SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 0) (N := M.toSmoothMfld) (ι i).1
      y = 1 := by
    unfold SmoothMfld.jacobianSign
    exact (congrArg _ (LinearMap.det_eq_one_of_subsingleton
      (M := EuclideanSpace ℝ (Fin 0)) _)).trans sign_one
  rw [h2] at h1
  exact h1.trans (one_mul 1)

/-- Not every oriented manifold is a disjoint union of discs: the point with the opposite
orientation is not empty and the point `ℝ⁰` does not embed in it, so that no family of discs
covers it. -/
theorem not_isDiscUnion_reverse_euclidean_zero :
    ¬OrientedMfld.IsDiscUnion (reverse (OrientedMfld.euclidean 0)) := fun h => by
  have h1 : (-(1 : SignType)) = 1 :=
    sign_eq_one_of_isDiscUnion_zero h (0 : EuclideanSpace ℝ (Fin 0))
  exact absurd h1 (by decide)

/-- Being a disjoint union of discs is a condition: some oriented manifold of dimension zero is
none. -/
theorem exists_not_isDiscUnion : ∃ M : OrientedMfld 0, ¬OrientedMfld.IsDiscUnion M :=
  ⟨_, not_isDiscUnion_reverse_euclidean_zero⟩

/-- The object `ℝⁿ` of the category of discs is the oriented manifold `ℝⁿ`. -/
theorem obj_discEuclidean (n : ℕ) : (Disc.euclidean n).obj = OrientedMfld.euclidean n :=
  rfl

/-- The disc `ℝⁿ` has a point: it is not the empty union of discs. -/
theorem nonempty_carrier_discEuclidean (n : ℕ) : Nonempty (Disc.euclidean n).obj.carrier :=
  ⟨(0 : EuclideanSpace ℝ (Fin n))⟩

/-- The disc `ℝⁿ` is connected: it is one disc and not a union of several. -/
theorem connectedSpace_carrier_discEuclidean (n : ℕ) :
    ConnectedSpace (Disc.euclidean n).obj.carrier :=
  inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin n)))

/-- A connected disjoint union of discs is a single disc, hence simply connected: the discs are
disjoint, so each is open and closed. -/
theorem simplyConnectedSpace_of_isDiscUnion {n : ℕ} (M : OrientedMfld n)
    (h : OrientedMfld.IsDiscUnion M) [ConnectedSpace M.carrier] :
    SimplyConnectedSpace M.carrier := by
  obtain ⟨k, ι, hd, hcov⟩ := h
  obtain ⟨x⟩ := (inferInstance : Nonempty M.carrier)
  obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.1 hcov x
  have ho : ∀ j, IsOpen (Set.range (ι j).1) := fun j => (ι j).1.2.1.isOpen_range
  have hc : IsClosed (Set.range (ι i).1) := by
    rw [← isOpen_compl_iff]
    have : (Set.range (ι i).1)ᶜ = ⋃ (j) (_ : j ≠ i), Set.range (ι j).1 := by
      refine Set.ext fun y => ⟨fun hy => ?_, ?_⟩
      · obtain ⟨j, hj⟩ := Set.iUnion_eq_univ_iff.1 hcov y
        exact Set.mem_iUnion₂.2 ⟨j, fun e => hy (e ▸ hj), hj⟩
      · intro hy
        obtain ⟨j, hji, hj⟩ := Set.mem_iUnion₂.1 hy
        exact Set.disjoint_left.1 (hd hji) hj
    rw [this]
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j
  have hu : Set.range (ι i).1 = Set.univ :=
    IsClopen.eq_univ ⟨hc, ho i⟩ ⟨x, hi⟩
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ M.carrier :=
    (ι i).1.2.1.isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _))
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The punctured plane with the orientation of the plane. -/
noncomputable def puncturedPlane : OrientedMfld 2 where
  toSmoothMfld := SmoothMfld.puncturedPlane
  orientation :=
    { sign := fun _ => 1
      sign_ne_zero := fun _ => one_ne_zero
      isLocallyConstant := fun φ => by
        let incl : SmoothMfld.puncturedPlane ⟶ SmoothMfld.euclidean 2 :=
          SmoothMfld.homMk SmoothMfld.puncturedPlaneIncl
            SmoothMfld.planeMinusOrigin.isOpen.isOpenEmbedding_subtypeVal
            (FactorizationHomology.isLocalDiffeomorph_opens_val SmoothMfld.planeMinusOrigin)
        have h := OrientedMfld.isLocallyConstant_jacobianSign (φ ≫ incl)
        have e : ∀ y : EuclideanSpace ℝ (Fin 2),
            SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 2) (φ ≫ incl) y =
              1 * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 2) φ y := fun y => by
          refine (SmoothMfld.jacobianSign_comp (f := φ) (g := incl)
            (SmoothMfld.mdifferentiableAt_hom incl _)
            (SmoothMfld.mdifferentiableAt_hom φ y)).trans ?_
          congr 1
          unfold SmoothMfld.jacobianSign
          erw [(SmoothMfld.hasMFDerivAt_puncturedPlaneIncl (φ y)).mfderiv]
          exact (congrArg _ LinearMap.det_id).trans sign_one
        simpa only [e] using h }

/-- The punctured plane is no disjoint union of discs, connected as it is and not simply
connected. -/
theorem not_isDiscUnion_puncturedPlane : ¬OrientedMfld.IsDiscUnion puncturedPlane := fun h => by
  have : ConnectedSpace puncturedPlane.carrier :=
    isConnected_iff_connectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 2))).isConnected
  exact SmoothMfld.not_simplyConnectedSpace_puncturedPlane
    (simplyConnectedSpace_of_isDiscUnion puncturedPlane h)

end OrientedMfld.Sanity

namespace OrientedDiscAlgebra.Sanity

open CategoryTheory MonoidalCategory Opposite OrientedMfld

variable {n : ℕ} (S : Type)

/-- The continuous map under an embedding of unions of discs. -/
def toContinuousMap {U V : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory}
    (f : U ⟶ V) : C(U.obj.carrier, V.obj.carrier) :=
  ⟨⇑f.hom.1, f.hom.1.2.1.continuous⟩

/-- The restriction of a locally constant function along an embedding of unions of discs. -/
def restrict {U V : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory}
    (f : U ⟶ V) (φ : LocallyConstant V.obj.carrier S) :
    LocallyConstant U.obj.carrier S :=
  φ.comap (toContinuousMap f)

/-- Isotopic embeddings restrict locally constant functions in the same way: along a path of
embeddings the image of a point moves continuously, and a locally constant function is constant
along it. -/
theorem restrict_eq_of_joined {U V : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory}
    {f g : U ⟶ V} (h : Joined f g) :
    restrict S f = restrict S g := by
  obtain ⟨γ⟩ := h
  funext φ
  refine LocallyConstant.ext fun x => ?_
  have hc : Continuous fun t => (γ t).hom.1 x :=
    (SmoothMfld.Sanity.continuous_eval_embeddingSpace n U.obj V.obj x).comp
      (continuous_induced_dom.comp γ.continuous)
  have hl : IsLocallyConstant fun t => φ ((γ t).hom.1 x) := φ.isLocallyConstant.comp_continuous hc
  have := hl.apply_eq_of_preconnectedSpace 0 1
  simp only [Path.source, Path.target] at this
  exact this

/-- The functor of locally constant functions with values in `S`, from the unions of discs to
the opposite of the category of sets: an embedding acts by restriction. -/
def locConstFunctor : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory ⥤ Typeᵒᵖ where
  obj U := op (LocallyConstant U.obj.carrier S)
  map f := (TypeCat.ofHom (restrict S f)).op
  map_id _ := rfl
  map_comp _ _ := rfl

variable {S}

/-- Locally constant functions glue along a disjoint cover: a locally constant function on `Z`
is the same as a pair of locally constant functions on the two parts `X` and `Y`. -/
theorem bijective_restrict_pair {X Y Z : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory}
    (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsotopyDiscAlgebra.IsDisjointCover (IsDiscUnion.ι ⋙ OrientedMfld.toSmooth n) i j) :
    Function.Bijective fun φ : LocallyConstant Z.obj.carrier S =>
      (restrict S i φ, restrict S j φ) := by
  have hcov : ∀ z : Z.obj.carrier, z ∉ Set.range ⇑i.hom.1 → z ∈ Set.range ⇑j.hom.1 := fun z hz =>
    ((Set.mem_union _ _ _).1 (h.2 ▸ Set.mem_univ z)).resolve_left hz
  have hdis : ∀ y : Y.obj.carrier, j.hom.1 y ∉ Set.range ⇑i.hom.1 := fun y hy =>
    Set.disjoint_left.1 h.1 hy ⟨y, rfl⟩
  refine ⟨fun φ ψ hφψ => LocallyConstant.ext fun z => ?_, fun ab => ?_⟩
  · by_cases hz : z ∈ Set.range ⇑i.hom.1
    · obtain ⟨x, rfl⟩ := hz
      exact DFunLike.congr_fun (congrArg Prod.fst hφψ) x
    · obtain ⟨y, rfl⟩ := hcov z hz
      exact DFunLike.congr_fun (congrArg Prod.snd hφψ) y
  · obtain ⟨a, b⟩ := ab
    classical
    let χ : Z.obj.carrier → S := fun z =>
      if hz : z ∈ Set.range ⇑i.hom.1 then a hz.choose else b (hcov z hz).choose
    have hχi : ∀ x, χ (i.hom.1 x) = a x := fun x => by
      have hx : i.hom.1 x ∈ Set.range ⇑i.hom.1 := ⟨x, rfl⟩
      simp only [χ, dif_pos hx]
      exact congrArg a (i.hom.1.2.1.injective hx.choose_spec)
    have hχj : ∀ y, χ (j.hom.1 y) = b y := fun y => by
      simp only [χ, dif_neg (hdis y)]
      exact congrArg b (j.hom.1.2.1.injective (hcov _ (hdis y)).choose_spec)
    let _ : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    have hc : Continuous χ := continuous_iff_continuousAt.2 fun z => by
      by_cases hz : z ∈ Set.range ⇑i.hom.1
      · obtain ⟨x, rfl⟩ := hz
        exact (i.hom.1.2.1.continuousAt_iff).1 (a.isLocallyConstant.continuous.continuousAt.congr
          (Filter.Eventually.of_forall fun x' => (hχi x').symm))
      · obtain ⟨y, rfl⟩ := hcov z hz
        exact (j.hom.1.2.1.continuousAt_iff).1 (b.isLocallyConstant.continuous.continuousAt.congr
          (Filter.Eventually.of_forall fun y' => (hχj y').symm))
    exact ⟨⟨χ, (IsLocallyConstant.iff_continuous χ).2 hc⟩,
      Prod.ext (LocallyConstant.ext hχi) (LocallyConstant.ext hχj)⟩

variable (n S) in
/-- An algebra on the oriented discs in the opposite of the category of sets, whose monoidal product
is the product of sets: the locally constant functions with values in a set `S`. The functor sends
a union of discs `U` to the set of locally constant functions `U → S` and an embedding to the
restriction along it, the same for isotopic embeddings; the unit is the map to a point, and the
multiplication along a disjoint cover is the pair of restrictions, a bijection because locally
constant functions glue. -/
def locConst :
    IsotopyDiscAlgebra (OrientedMfld.IsDiscUnion.ι ⋙ OrientedMfld.toSmooth n) Typeᵒᵖ where
  toFunctor := locConstFunctor S
  isotopy h := congrArg (fun k => (TypeCat.ofHom k).op) (restrict_eq_of_joined S h)
  unit X _ := (TypeCat.ofHom fun _ : LocallyConstant X.obj.carrier S => PUnit.unit).op
  isIso_unit X h := by
    have hopen : ∀ t : Set X.obj.carrier, IsOpen t := fun t => by
      rw [Set.eq_empty_of_forall_notMem (s := t) fun x _ => h.false x]
      exact isOpen_empty
    have : IsIso (TypeCat.ofHom fun _ : LocallyConstant X.obj.carrier S => PUnit.unit) :=
      (isIso_iff_bijective _).2 ⟨fun φ ψ _ => LocallyConstant.ext fun x => (h.false x).elim,
        fun _ => ⟨⟨fun x => (h.false x).elim, fun s => hopen _⟩, rfl⟩⟩
    exact isIso_op _
  mul i j _ := (TypeCat.ofHom fun φ : LocallyConstant _ S => (restrict S i φ, restrict S j φ)).op
  isIso_mul i j h := by
    have : IsIso (TypeCat.ofHom fun φ : LocallyConstant _ S =>
        (restrict S i φ, restrict S j φ)) :=
      (isIso_iff_bijective _).2 (bijective_restrict_pair i j h)
    exact isIso_op _
  mul_natural i j i' j' h h' f g k hi hj := Quiver.Hom.unop_inj (by
    ext φ
    have e1 : restrict S f (restrict S i' φ) = restrict S i (restrict S k φ) :=
      congrArg (fun m => restrict S m φ) hi.symm
    have e2 : restrict S g (restrict S j' φ) = restrict S j (restrict S k φ) :=
      congrArg (fun m => restrict S m φ) hj.symm
    exact Prod.ext e1 e2)
  mul_comm i j h h' := Quiver.Hom.unop_inj (by
    ext φ
    rfl)
  mul_assoc a b w k c d i w' h₁ h₂ h₃ h₄ h5 h6 h7 := Quiver.Hom.unop_inj (by
    ext φ
    have e1 : restrict S a (restrict S w φ) = restrict S i φ :=
      congrArg (fun m => restrict S m φ) h5
    have e2 : restrict S b (restrict S w φ) = restrict S c (restrict S w' φ) :=
      congrArg (fun m => restrict S m φ) h6
    have e3 : restrict S d (restrict S w' φ) = restrict S k φ :=
      congrArg (fun m => restrict S m φ) h7
    exact Prod.ext (Prod.ext e1 e2) e3.symm)
  unit_mul e hX h := Quiver.Hom.unop_inj (by
    ext φ
    rfl)

/-- The empty union of discs. -/
def emptyDisc (n : ℕ) : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory :=
  ⟨⟨SmoothMfld.empty n, SmoothMfld.Orientation.empty n⟩, 0, fun i => i.elim0,
    fun i => i.elim0, Set.eq_univ_of_forall fun y => Empty.elim y⟩

/-- The underlying object of the algebra of locally constant functions is its value on the one
disc `ℝⁿ`: the set of locally constant functions `ℝⁿ → S`. -/
theorem underlying_locConst (n : ℕ) (S : Type) :
    (locConst n S).toFunctor.obj (Disc.euclidean n) =
      op (LocallyConstant (EuclideanSpace ℝ (Fin n)) S) := rfl

/-- The source's `E = F_E(ℝⁿ)` for the algebra of locally constant functions with values in
`S`: `ℝⁿ` is connected, so a locally constant function on it is constant, and the underlying
object is a copy of `S`. -/
theorem nonempty_underlying_locConst_equiv (n : ℕ) (S : Type) :
    Nonempty (unop ((locConst n S).toFunctor.obj (Disc.euclidean n)) ≃ S) := by
  let e : LocallyConstant (EuclideanSpace ℝ (Fin n)) S ≃ S :=
    { toFun := fun φ => φ 0
      invFun := fun s => LocallyConstant.const _ s
      left_inv := fun φ => LocallyConstant.ext fun x =>
        φ.isLocallyConstant.apply_eq_of_preconnectedSpace 0 x
      right_inv := fun _ => rfl }
  exact ⟨e⟩

/-- On the empty union of discs the algebra of locally constant functions takes the value of
the monoidal unit: a set with one element. -/
theorem nonempty_unique_locConst_obj_emptyDisc (n : ℕ) (S : Type) :
    Nonempty (Unique (unop ((locConst n S).toFunctor.obj (emptyDisc n)))) :=
  ⟨{  default := (⟨fun x => Empty.elim x, fun _ => isOpen_discrete _⟩ :
        LocallyConstant Empty S)
      uniq := fun _ => LocallyConstant.ext fun x => Empty.elim x }⟩

/-- The underlying object is the value on one disc, not on the empty union of discs: for the
locally constant functions with two values the first is a set with two elements and the second
a set with one, and there is no bijection between them. -/
theorem isEmpty_underlying_locConst_equiv_obj_emptyDisc (n : ℕ) :
    IsEmpty (unop ((locConst n Bool).toFunctor.obj (Disc.euclidean n)) ≃
      unop ((locConst n Bool).toFunctor.obj (emptyDisc n))) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨f⟩ := nonempty_underlying_locConst_equiv n Bool
  obtain ⟨u⟩ := nonempty_unique_locConst_obj_emptyDisc n Bool
  have h : f.symm true = f.symm false := e.injective (u.uniq _ |>.trans (u.uniq _).symm)
  exact Bool.noConfusion (f.symm.injective h)

/-- The underlying object is the value on one disc, not on two: for the locally constant
functions with two values the monoidal square of the underlying object is a set with four
elements, and there is no bijection from it to the underlying object. -/
theorem isEmpty_tensor_underlying_locConst_equiv (n : ℕ) :
    IsEmpty (unop (((locConst n Bool).toFunctor.obj (Disc.euclidean n)) ⊗
        ((locConst n Bool).toFunctor.obj (Disc.euclidean n))) ≃
      unop ((locConst n Bool).toFunctor.obj (Disc.euclidean n))) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨f⟩ := nonempty_underlying_locConst_equiv n Bool
  let g : Bool × Bool ≃ Bool := ((f.symm.prodCongr f.symm).trans e).trans f
  have h := Fintype.card_congr g
  simp at h

/-- The first copy of `ℝⁿ` in `ℝⁿ ⊔ ℝⁿ`, as an orientation-preserving embedding. -/
noncomputable def inlEuclidean (n : ℕ) :
    OrientedMfld.euclidean n ⟶ OrientedMfld.euclidean n ⊗ OrientedMfld.euclidean n :=
  (ρ_ _).inv ≫ (_ ◁ OrientedMfld.Sanity.emptyHom _)

/-- The second copy of `ℝⁿ` in `ℝⁿ ⊔ ℝⁿ`, as an orientation-preserving embedding. -/
noncomputable def inrEuclidean (n : ℕ) :
    OrientedMfld.euclidean n ⟶ OrientedMfld.euclidean n ⊗ OrientedMfld.euclidean n :=
  (λ_ _).inv ≫ (OrientedMfld.Sanity.emptyHom _ ▷ _)

/-- The first copy of `ℝⁿ` in `ℝⁿ ⊔ ℝⁿ` is the left inclusion. -/
theorem inlEuclidean_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ((inlEuclidean n).1 x : (OrientedMfld.euclidean n ⊗ OrientedMfld.euclidean n).carrier) =
      Sum.inl x := rfl

/-- The second copy of `ℝⁿ` in `ℝⁿ ⊔ ℝⁿ` is the right inclusion. -/
theorem inrEuclidean_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ((inrEuclidean n).1 x : (OrientedMfld.euclidean n ⊗ OrientedMfld.euclidean n).carrier) =
      Sum.inr x := rfl

/-- The two copies of `ℝⁿ` in `ℝⁿ ⊔ ℝⁿ` are disjoint. -/
theorem disjoint_range_inlEuclidean_inrEuclidean (n : ℕ) :
    Disjoint (Set.range ⇑(inlEuclidean n).1) (Set.range ⇑(inrEuclidean n).1) :=
  Set.disjoint_left.2 (by
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Sum.inr_ne_inl hy)

/-- The union `ℝⁿ ⊔ ℝⁿ` of two discs. -/
noncomputable def pairDisc (n : ℕ) : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory :=
  ⟨OrientedMfld.euclidean n ⊗ OrientedMfld.euclidean n, 2, ![inlEuclidean n, inrEuclidean n],
    fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact disjoint_range_inlEuclidean_inrEuclidean n
      · exact (disjoint_range_inlEuclidean_inrEuclidean n).symm
      · exact (hij rfl).elim,
    Set.eq_univ_of_forall fun p => by
      rcases p with x | x
      · exact Set.mem_iUnion.2 ⟨0, x, rfl⟩
      · exact Set.mem_iUnion.2 ⟨1, x, rfl⟩⟩

/-- The two copies of `ℝⁿ` form a disjoint cover of `ℝⁿ ⊔ ℝⁿ`. -/
theorem isDisjointCover_pairDisc (n : ℕ) :
    IsotopyDiscAlgebra.IsDisjointCover (IsDiscUnion.ι ⋙ OrientedMfld.toSmooth n)
      (ObjectProperty.homMk (inlEuclidean n) : Disc.euclidean n ⟶ pairDisc n)
      (ObjectProperty.homMk (inrEuclidean n) : Disc.euclidean n ⟶ pairDisc n) :=
  ⟨disjoint_range_inlEuclidean_inrEuclidean n, Set.eq_univ_of_forall fun p => by
    rcases p with x | x
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩⟩

/-- On objects an algebra on the oriented discs is fixed by its underlying object: for every such
algebra `A` in a symmetric monoidal category, the multiplication along the two copies of `ℝⁿ` is an
isomorphism from `A(ℝⁿ) ⊗ A(ℝⁿ)` to the value of `A` on `ℝⁿ ⊔ ℝⁿ`. -/
theorem nonempty_underlying_tensor_underlying_iso {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C]
    (A : IsotopyDiscAlgebra (OrientedMfld.IsDiscUnion.ι ⋙ OrientedMfld.toSmooth n) C) :
    Nonempty (A.toFunctor.obj (Disc.euclidean n) ⊗ A.toFunctor.obj (Disc.euclidean n) ≅
      A.toFunctor.obj (pairDisc n)) :=
  ⟨@asIso _ _ _ _ (A.mul _ _ (isDisjointCover_pairDisc n))
    (A.isIso_mul _ _ (isDisjointCover_pairDisc n))⟩

end OrientedDiscAlgebra.Sanity

namespace DiscModule.Sanity

open CategoryTheory MonoidalCategory OrientedMfld AdditionalLemmas.DiscAlgebra

attribute [local instance] markedMonoidal markedSymmetric forgetMarksBraided isMonoidal_markedDisc
  forgetMarksDiscBraided

universe u v

variable {n : ℕ} {L : Type} {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- A disc algebra is a module over itself: forgetting the marked points gives a symmetric monoidal
functor on marked discs, with the same value at the marked disc as at the disc. -/
theorem exists_discModule_markedDisc (l : L)
    (F : IsotopyDiscAlgebra (IsDiscUnion.ι ⋙ OrientedMfld.toSmooth n) C) :
    ∃ M : DiscModule _ C (markedU n L) (MarkedDisc.ofDisc n L) (markedDisc n l) F,
      Nonempty (M.obj ≅ F.toFunctor.obj (Disc.euclidean n)) :=
  ⟨forgetMarksModule l F, ⟨Iso.refl _⟩⟩

/-- On itself a disc algebra acts by its product and the embedding of the discs. -/
theorem act_forgetMarksModule (l : L)
    (F : IsotopyDiscAlgebra (IsDiscUnion.ι ⋙ OrientedMfld.toSmooth n) C)
    {X : (IsDiscUnion (n := n)).FullSubcategory}
    (e : (MarkedDisc.ofDisc n L).obj X ⊗ markedDisc n l ⟶ markedDisc n l) :
    act (forgetMarksModule l F) e =
      F.mul (discInl X (Disc.euclidean n)) (discInr X (Disc.euclidean n))
        (isDisjointCover_discInl X (Disc.euclidean n)) ≫
          F.toFunctor.map ((forgetMarksDisc n L).map e) := by
  let G := forgetMarksDisc n L
  have h : Functor.LaxMonoidal.μ (G ⋙ F.toFunctor) ((MarkedDisc.ofDisc n L).obj X)
      (markedDisc n l) = Functor.LaxMonoidal.μ F.toFunctor X (Disc.euclidean n) :=
    (Functor.LaxMonoidal.comp_μ _ _ _ _).trans
      ((congrArg _ (F.toFunctor.map_id _)).trans (Category.comp_id _))
  exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans
    (congrArg (· ≫ F.toFunctor.map (G.map e)) h))

/-- The value of a module at discs beside the marked disc is the tensor product of the algebra and
the module. -/
theorem nonempty_iso_tensor {D : Type u} [Category.{v} D] {U : D ⥤ SmoothMfld n}
    [∀ X Y : D, TopologicalSpace (X ⟶ Y)] {Dm : Type*} [Category Dm] [MonoidalCategory Dm]
    [SymmetricCategory Dm] [∀ X Y : Dm, TopologicalSpace (X ⟶ Y)] {Um : Dm ⥤ SmoothMfld n}
    [Um.Braided] {j : D ⥤ Dm} {marked : Dm} {A : IsotopyDiscAlgebra U C}
    (M : DiscModule U C Um j marked A) (X : D) :
    Nonempty (A.toFunctor.obj X ⊗ M.obj ≅ M.toDiscAlgebra.toFunctor.obj (j.obj X ⊗ marked)) :=
  ⟨whiskerRightIso (M.restrict.symm.app X) _ ≪≫
    Functor.Monoidal.μIso M.toDiscAlgebra.toFunctor (j.obj X) marked⟩

/-- On marked discs the products along pairs of morphisms do not make a module. -/
theorem exists_isEmpty_unionProducts (n : ℕ) (l : L) :
    ∃ F : IsotopyDiscAlgebra (markedU n L) Type, IsEmpty (UnionProducts F) :=
  ⟨markedBool n L, isEmpty_unionProducts_markedBool n l⟩

end DiscModule.Sanity
