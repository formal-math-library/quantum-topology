import Canon.DefectTQFT.FRS.TwoPoint
import Canon.Lemmas.DefectTQFT.FRS.ScalarTheory
import Canon.Lemmas.DefectTQFT.FRS.TwoPointFilling.Filling
import Canon.Lemmas.FurtherTheory.TwoPoint.CouponNumber
import Canon.Lemmas.FurtherTheory.TwoPoint.CyclicThree
import Canon.Lemmas.FurtherTheory.TwoPoint.SheetMarks
import Canon.Lemmas.FurtherTheory.TwoPoint.SphereBalls
import Canon.Lemmas.FSymbol.OfSimples
import Canon.TensorCat.FRS.SpecialFrobenius.Sanity

/-!
# Tests for the two-point functions

* A two-point function is unique, and unchanged when all maps of the theory are multiplied by a
  number other than `0`.
* What fails: a theory all whose maps vanish has no two-point function; no second bilinear form.
* Values: over the scalars the two-point functions multiply the two fields, and divide by the
  numbers on the arcs; such a product is one as soon as the sheets exist.
* An example: on the disc the sheets exist for every two fields over the scalars, so there the
  product is the two-point function; it is not `0` and not degenerate.
* Values: the correlator vanishes exactly when the two-point function does; with one of the fields
  `0` it vanishes.
* An example on the sphere: for every two bulk fields the round sphere, its double and the two
  balls with their coupons exist; the two-point function is read there on every cobordism of the
  construction.
* The sheets: the arcs over the upper sheet are `i` from the north and `i'` from the south pole,
  those over the lower sheet `j` and `j'`; on the disc `U` starts at the first field.  No other
  colours fill the doubles, and the coupons are `e` above and `e'` below.
* The source's case: where the space of the double is a line with the balls as basis, as for
  simple objects in a modular category, the two-point function is the coordinate of the
  correlator; another normalisation of a coupon between simple objects is a multiple, and where
  the vector of the ball is multiplied along with it, changes the function by that factor.
* An example with distinct simple labels in the modular category of three lines, with the unit as
  special symmetric algebra: fields other than `0`, their discs with balls, and no ball with the
  labels exchanged.
* Non-degeneracy, in the scalar case.  That in a modular category two-point functions exist for
  the simple objects and are perfect pairings is part of the factorisation theorem.
-/

noncomputable section

universe v u

namespace DefectTQFT.FRS.TwoPointTest

open CategoryTheory MonoidalCategory MonObj DGGPR

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A]
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] in
theorem fillingVector_smul {S : DecoratedSurface C}
    (B : DecoratedCobordism DecoratedSurface.empty S) (a : k) :
    fillingVector (fun M => a • map M) unit B = a • fillingVector map unit B := by
  simp [fillingVector]

/-- The product is the coefficient form of the products of numbers with the number `1`, and its
negative is none. -/
theorem isCoefficientForm_mul :
    IsCoefficientForm (H := fun _ : Unit => ℚ) (LinearMap.mul ℚ ℚ)
        (fun a b => {⟨(), a * b, 1⟩}) ∧
      ¬ IsCoefficientForm (H := fun _ : Unit => ℚ) (-LinearMap.mul ℚ ℚ)
        (fun a b => {⟨(), a * b, 1⟩}) := by
  refine ⟨fun a b => ⟨⟨(), a * b, 1, rfl, one_ne_zero⟩, ?_⟩, fun h => ?_⟩
  · rintro i v w hx
    cases Set.mem_singleton_iff.1 hx
    simp
  · have := (h 1 1).2 () (1 * 1) 1 rfl
    norm_num at this

section Bulk

variable {i j i' j' : C} {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ}
  {P P' : bulkFields k A i j →ₗ[k] bulkFields k A i' j' →ₗ[k] k}

/-- The two-point function on the sphere is unique. -/
theorem isBulkPairing_unique
    (h : IsCoefficientForm (H := fun S => (obj S : Type v)) P (spherePairs map unit e e'))
    (h' : IsCoefficientForm (H := fun S => (obj S : Type v)) P' (spherePairs map unit e e')) :
    P = P' := by
  refine LinearMap.ext fun φ => LinearMap.ext fun φ' => ?_
  obtain ⟨⟨i, v, w, hx, hne⟩, hall⟩ := h φ φ'
  exact smul_left_injective k hne ((hall i v w hx).symm.trans ((h' φ φ').2 i v w hx))

/-- What fails: a bilinear form other than the two-point function is none. -/
theorem not_isBulkPairing_of_ne (h : IsCoefficientForm (H := fun S => (obj S : Type v)) P
    (spherePairs map unit e e')) (hne : P' ≠ P) :
    ¬ IsCoefficientForm (H := fun S => (obj S : Type v)) P' (spherePairs map unit e e') :=
  fun h' => hne (isBulkPairing_unique h' h)

/-- What fails: with all maps `0` there is no two-point function on the sphere. -/
theorem not_isBulkPairing_zero :
    ¬ IsCoefficientForm (H := fun S => (obj S : Type v)) P
      (spherePairs (obj := obj) (fun _ => 0) unit e e') := fun h => by
  obtain ⟨⟨i, v, w, ⟨T, D, v', coord, B, -, -, -, hx⟩, hne⟩, -⟩ := h 0 0
  cases hx
  exact hne (by simp [fillingVector])

/-- Multiplying all maps by a non-zero number keeps the two-point function. -/
theorem isBulkPairing_smul (h : IsCoefficientForm (H := fun S => (obj S : Type v)) P
    (spherePairs map unit e e')) {a : k} (ha : a ≠ 0) :
    IsCoefficientForm (H := fun S => (obj S : Type v)) P
      (spherePairs (fun M => a • map M) unit e e') := fun φ φ' => by
  obtain ⟨⟨i, _, w, ⟨T, D, v, coord, B, ⟨M, hM, hMv⟩, hc, hB, hx⟩, hne⟩, hall⟩ := h φ φ'
  cases hx
  refine ⟨⟨D.surface, a • v, _, ⟨T, D, a • v, coord, B, ⟨M, hM, by rw [fillingVector_smul, hMv]⟩,
    hc, hB, rfl⟩, by rw [fillingVector_smul]; exact smul_ne_zero ha hne⟩, ?_⟩
  rintro i v w ⟨T, D, _, coord, B, ⟨M, hM, rfl⟩, hc, hB, hx⟩
  cases hx
  rw [fillingVector_smul, fillingVector_smul, smul_comm,
    hall _ _ _ ⟨T, D, _, coord, B, ⟨M, hM, rfl⟩, hc, hB, rfl⟩]

/-- Values: there is, for all fields, a correlator that vanishes exactly when their two-point
function does; with the field `0` at the north pole it vanishes. -/
theorem exists_correlator_bulk (h : IsCoefficientForm (H := fun S => (obj S : Type v)) P
    (spherePairs map unit e e')) (φ : bulkFields k A i j)
    (φ' : bulkFields k A i' j') :
    ∃ (T : TwoPointSphere A i j i' j' φ φ') (D : Double T.sheet) (v : obj D.surface),
      IsCorrelatorVector map unit D v ∧ (v = 0 ↔ P φ φ' = 0) ∧ (φ = 0 → v = 0) := by
  obtain ⟨⟨_, _, w, ⟨T, D, v, coord, B, hv, hc, hB, hx⟩, hne⟩, hall⟩ := h φ φ'
  cases hx
  have e := hall _ _ _ ⟨T, D, v, coord, B, hv, hc, hB, rfl⟩
  refine ⟨T, D, v, hv, ?_, fun h0 => ?_⟩
  · rw [e, smul_eq_zero, or_iff_left hne]
  · subst h0
    rw [e, map_zero, LinearMap.zero_apply, zero_smul]

/-- In a theory: the two-point function is the coefficient form of the pairs of the correlators
and the balls, it is unique, and its correlators are correlators of that theory. -/
theorem isBulkPairing_theory {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
    (h : IsBulkPairing Z e e' P) (h' : IsBulkPairing Z e e' P') (φ : bulkFields k A i j)
    (φ' : bulkFields k A i' j') :
    P = P' ∧ ∃ (T : TwoPointSphere A i j i' j' φ φ') (D : Double T.sheet) (v : Z.obj D.surface),
      IsCorrelator Z D v ∧ (v = 0 ↔ P φ φ' = 0) ∧ (φ = 0 → v = 0) :=
  ⟨isBulkPairing_unique h h', exists_correlator_bulk h φ φ'⟩

/-- The normalisation in a theory: a multiple of a non-zero two-point function on the sphere by a
number other than `1` is none, and `0` is one exactly when the two-point function is `0`. -/
theorem isBulkPairing_normalised {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
    (h : IsBulkPairing Z e e' P) :
    (P ≠ 0 → ∀ a : k, a ≠ 1 → ¬ IsBulkPairing Z e e' (a • P)) ∧
      (IsBulkPairing Z e e' (0 : bulkFields k A i j →ₗ[k] bulkFields k A i' j' →ₗ[k] k) ↔ P = 0) :=
  ⟨fun hP a ha h' => ha (by
      by_contra hne
      refine hP (LinearMap.ext fun φ => LinearMap.ext fun φ' => ?_)
      have e := congrArg (fun Q => Q φ φ') (isBulkPairing_unique h' h)
      simp only [LinearMap.smul_apply, smul_eq_mul] at e
      exact (mul_eq_zero.1 (show (a - 1) * P φ φ' = 0 by
        rw [sub_mul, e, _root_.one_mul, sub_self])).resolve_left
        (sub_ne_zero.2 hne)),
    fun h0 => isBulkPairing_unique h h0, fun hP => hP ▸ h⟩

end Bulk

section Boundary

variable {M N : Mod C A} {U U' : C} {e : U ≅ U'ᘁ}
  {P P' : boundaryFields k M N U →ₗ[k] boundaryFields k N M U' →ₗ[k] k}

/-- The two-point function on the disc is unique. -/
theorem isBoundaryPairing_unique
    (h : IsCoefficientForm (H := fun S => (obj S : Type v)) P (discPairs map unit e))
    (h' : IsCoefficientForm (H := fun S => (obj S : Type v)) P' (discPairs map unit e)) :
    P = P' := by
  refine LinearMap.ext fun ψ => LinearMap.ext fun ψ' => ?_
  obtain ⟨⟨i, v, w, hx, hne⟩, hall⟩ := h ψ ψ'
  exact smul_left_injective k hne ((hall i v w hx).symm.trans ((h' ψ ψ').2 i v w hx))

/-- What fails: a bilinear form other than the two-point function is none. -/
theorem not_isBoundaryPairing_of_ne (h : IsCoefficientForm (H := fun S => (obj S : Type v)) P
    (discPairs map unit e)) (hne : P' ≠ P) :
    ¬ IsCoefficientForm (H := fun S => (obj S : Type v)) P' (discPairs map unit e) :=
  fun h' => hne (isBoundaryPairing_unique h' h)

/-- What fails: with all maps `0` there is no two-point function on the disc. -/
theorem not_isBoundaryPairing_zero :
    ¬ IsCoefficientForm (H := fun S => (obj S : Type v)) P
      (discPairs (obj := obj) (fun _ => 0) unit e) := fun h => by
  obtain ⟨⟨i, v, w, ⟨T, D, v', coord, B, -, -, -, hx⟩, hne⟩, -⟩ := h 0 0
  cases hx
  exact hne (by simp [fillingVector])

/-- Multiplying all maps by a non-zero number keeps the two-point function. -/
theorem isBoundaryPairing_smul (h : IsCoefficientForm (H := fun S => (obj S : Type v)) P
    (discPairs map unit e)) {a : k} (ha : a ≠ 0) :
    IsCoefficientForm (H := fun S => (obj S : Type v)) P
      (discPairs (fun M => a • map M) unit e) := fun ψ ψ' => by
  obtain ⟨⟨i, _, w, ⟨T, D, v, coord, B, ⟨W, hW, hWv⟩, hc, hB, hx⟩, hne⟩, hall⟩ := h ψ ψ'
  cases hx
  refine ⟨⟨D.surface, a • v, _, ⟨T, D, a • v, coord, B, ⟨W, hW, by rw [fillingVector_smul, hWv]⟩,
    hc, hB, rfl⟩, by rw [fillingVector_smul]; exact smul_ne_zero ha hne⟩, ?_⟩
  rintro i v w ⟨T, D, _, coord, B, ⟨W, hW, rfl⟩, hc, hB, hx⟩
  cases hx
  rw [fillingVector_smul, fillingVector_smul, smul_comm,
    hall _ _ _ ⟨T, D, _, coord, B, ⟨W, hW, rfl⟩, hc, hB, rfl⟩]

/-- Values: there is, for all fields, a correlator that vanishes exactly when their two-point
function does; with the field `0` at the top it vanishes. -/
theorem exists_correlator_boundary
    (h : IsCoefficientForm (H := fun S => (obj S : Type v)) P (discPairs map unit e))
    (ψ : boundaryFields k M N U) (ψ' : boundaryFields k N M U') :
    ∃ (T : TwoPointDisc A M N U U' ψ ψ') (D : Double T.sheet) (v : obj D.surface),
      IsCorrelatorVector map unit D v ∧ (v = 0 ↔ P ψ ψ' = 0) ∧ (ψ = 0 → v = 0) := by
  obtain ⟨⟨_, _, w, ⟨T, D, v, coord, B, hv, hc, hB, hx⟩, hne⟩, hall⟩ := h ψ ψ'
  cases hx
  have e := hall _ _ _ ⟨T, D, v, coord, B, hv, hc, hB, rfl⟩
  refine ⟨T, D, v, hv, ?_, fun h0 => ?_⟩
  · rw [e, smul_eq_zero, or_iff_left hne]
  · subst h0
    rw [e, map_zero, LinearMap.zero_apply, zero_smul]

/-- In a theory: the two-point function on the disc is unique, and its correlators are
correlators of that theory. -/
theorem isBoundaryPairing_theory {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
    (h : IsBoundaryPairing Z e P) (h' : IsBoundaryPairing Z e P') (ψ : boundaryFields k M N U)
    (ψ' : boundaryFields k N M U') :
    P = P' ∧ ∃ (T : TwoPointDisc A M N U U' ψ ψ') (D : Double T.sheet) (v : Z.obj D.surface),
      IsCorrelator Z D v ∧ (v = 0 ↔ P ψ ψ' = 0) ∧ (ψ = 0 → v = 0) :=
  ⟨isBoundaryPairing_unique h h', exists_correlator_boundary h ψ ψ'⟩

/-- The normalisation in a theory: a multiple of a non-zero two-point function on the disc by a
number other than `1` is none, and `0` is one exactly when the two-point function is `0`. -/
theorem isBoundaryPairing_normalised {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
    (h : IsBoundaryPairing Z e P) :
    (P ≠ 0 → ∀ a : k, a ≠ 1 → ¬ IsBoundaryPairing Z e (a • P)) ∧
      (IsBoundaryPairing Z e
        (0 : boundaryFields k M N U →ₗ[k] boundaryFields k N M U' →ₗ[k] k) ↔ P = 0) :=
  ⟨fun hP a ha h' => ha (by
      by_contra hne
      refine hP (LinearMap.ext fun φ => LinearMap.ext fun φ' => ?_)
      have e := congrArg (fun Q => Q φ φ') (isBoundaryPairing_unique h' h)
      simp only [LinearMap.smul_apply, smul_eq_mul] at e
      exact (mul_eq_zero.1 (show (a - 1) * P φ φ' = 0 by
        rw [sub_mul, e, _root_.one_mul, sub_self])).resolve_left
        (sub_ne_zero.2 hne)),
    fun h0 => isBoundaryPairing_unique h h0, fun hP => hP ▸ h⟩

/-- Every two fields sit on the flat disc with a cobordism of the construction and a ball with an
arc, whatever the maps are. -/
theorem discPairs_nonempty (ψ : boundaryFields k M N U) (ψ' : boundaryFields k N M U') :
    (discPairs map unit e ψ ψ').Nonempty := by
  obtain ⟨W, hW⟩ := TwoPointDisc.exists_isFRSCobordism_flat ψ ψ'
  obtain ⟨B, hB⟩ := FlatDisc.exists_isArcBalls_turnedDouble (fun b => bif b then M else N)
    (c := fun b => bif b then U else U') (fun | true => ψ.1 | false => ψ'.1)
    (fun | true => ψ.2 | false => ψ'.2) e.hom
  exact ⟨_, TwoPointDisc.flat ψ ψ', TwoPointDisc.flatTurned ψ ψ', _, _, B, ⟨W, hW, rfl⟩,
    TwoPointDisc.isDiscDoubleCoord_turned, hB, rfl⟩

/-- An example, in every theory: on the flat unit disc with the fields at the ends of its vertical
diameter the vector of a cobordism of the construction is the two-point function times that of a
ball with a straight arc between the two marks. -/
theorem isBoundaryPairing_flat {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
    (h : IsBoundaryPairing Z e P) (ψ : boundaryFields k M N U)
    (ψ' : boundaryFields k N M U') :
    ∃ W B, IsFRSCobordism (TwoPointDisc.flatTurned ψ ψ') W ∧
      IsArcBalls (fun s => ((0 : Fin 1), RoundSheets.spacePoint (FlatDisc.turn s)))
        (fun _ b => bif b then U else U') (fun _ => e.hom) B ∧
      fillingVector Z.map Z.unit W = P ψ ψ' • fillingVector Z.map Z.unit B := by
  obtain ⟨W, hW⟩ := TwoPointDisc.exists_isFRSCobordism_flat ψ ψ'
  obtain ⟨B, hB⟩ := FlatDisc.exists_isArcBalls_turnedDouble (fun b => bif b then M else N)
    (c := fun b => bif b then U else U') (fun | true => ψ.1 | false => ψ'.1)
    (fun | true => ψ.2 | false => ψ'.2) e.hom
  exact ⟨W, B, hW, hB, (h ψ ψ').2 _ _ _ ⟨TwoPointDisc.flat ψ ψ', TwoPointDisc.flatTurned ψ ψ', _,
    _, B, ⟨W, hW, rfl⟩, TwoPointDisc.isDiscDoubleCoord_turned, hB, rfl⟩⟩

end Boundary

section Source

/-- In the source's setting, where the balls give a basis of the space of every double, a number
per pair of fields is the coefficient form exactly when it is the coordinate of the first vector
in that basis. -/
theorem isCoefficientForm_iff_coord {R : Type*} [Field R] {V W : Type*} [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {J : Type*} {H : J → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)] {P : V →ₗ[R] W →ₗ[R] R}
    {S : V → W → Set (Σ i, H i × H i)} (hne : ∀ a b, (S a b).Nonempty)
    (hbasis : ∀ a b i v w, (⟨i, (v, w)⟩ : Σ i, H i × H i) ∈ S a b →
      ∃ β : Module.Basis (Fin 1) R (H i), β 0 = w) :
    IsCoefficientForm P S ↔ ∀ a b i v w, (⟨i, (v, w)⟩ : Σ i, H i × H i) ∈ S a b →
      ∀ β : Module.Basis (Fin 1) R (H i), β 0 = w → β.repr v 0 = P a b := by
  refine ⟨fun h a b i v w hx β hβ => ?_, fun h a b => ?_⟩
  · rw [(h a b).2 i v w hx, ← hβ]
    simp
  · obtain ⟨⟨i, v, w⟩, hx⟩ := hne a b
    obtain ⟨β, hβ⟩ := hbasis a b i v w hx
    refine ⟨⟨i, v, w, hx, hβ ▸ β.ne_zero 0⟩, fun i v w hx => ?_⟩
    obtain ⟨β, hβ⟩ := hbasis a b i v w hx
    rw [← h a b i v w hx β hβ, ← hβ]
    exact ((β.sum_repr v).symm.trans (Fin.sum_univ_one _))

variable {i j i' j' : C} {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ} {M N : Mod C A} {U U' : C}
  {c : U ≅ U'ᘁ}

/-- The source's definition of the constant of the sphere given back: when the two balls form a
basis of the space of every double, here a line, the two-point function is the coordinate of the
correlator in it. -/
theorem isBulkPairing_iff_coord {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
    {P : bulkFields k A i j →ₗ[k] bulkFields k A i' j' →ₗ[k] k}
    (hne : ∀ φ φ', (spherePairs (A := A) Z.map Z.unit e e' φ φ').Nonempty)
    (hbasis : ∀ φ φ' S v w, (⟨S, (v, w)⟩ : Σ S, Z.obj S × Z.obj S) ∈
      spherePairs (A := A) Z.map Z.unit e e' φ φ' →
        ∃ β : Module.Basis (Fin 1) k (Z.obj S), β 0 = w) :
    IsBulkPairing Z e e' P ↔ ∀ φ φ' S v w, (⟨S, (v, w)⟩ : Σ S, Z.obj S × Z.obj S) ∈
      spherePairs (A := A) Z.map Z.unit e e' φ φ' →
        ∀ β : Module.Basis (Fin 1) k (Z.obj S), β 0 = w → β.repr v 0 = P φ φ' :=
  isCoefficientForm_iff_coord hne hbasis

/-- The source's definition of the constant of the disc given back: when the ball forms a basis of
the space of every double, the two-point function is the coordinate of the correlator in it; the
discs, cobordisms and balls are there for all fields. -/
theorem isBoundaryPairing_iff_coord {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
    {P : boundaryFields k M N U →ₗ[k] boundaryFields k N M U' →ₗ[k] k}
    (hbasis : ∀ ψ ψ' S v w, (⟨S, (v, w)⟩ : Σ S, Z.obj S × Z.obj S) ∈
      discPairs (M := M) (N := N) Z.map Z.unit c ψ ψ' →
        ∃ β : Module.Basis (Fin 1) k (Z.obj S), β 0 = w) :
    IsBoundaryPairing Z c P ↔ ∀ ψ ψ' S v w, (⟨S, (v, w)⟩ : Σ S, Z.obj S × Z.obj S) ∈
      discPairs (M := M) (N := N) Z.map Z.unit c ψ ψ' →
        ∀ β : Module.Basis (Fin 1) k (Z.obj S), β 0 = w → β.repr v 0 = P ψ ψ' :=
  isCoefficientForm_iff_coord discPairs_nonempty hbasis

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- The choice of the source's `λ` is harmless: between simple objects with scalar endomorphisms
every other coupon is a multiple by a number other than `0`. -/
theorem exists_coupon_eq_smul [IsAlgClosed k] [TensorCat.IsLocallyFinite k C] [Simple U]
    (c' : U ≅ U'ᘁ) : ∃ a : k, a ≠ 0 ∧ c'.hom = a • c.hom := by
  obtain ⟨a, ha⟩ := FSymbol.exists_eq_smul_id_of_simple (k := k) U (c'.hom ≫ c.inv)
  refine ⟨a, fun h => id_nonzero U ?_, ?_⟩
  · rw [← (c' ≪≫ c.symm).hom_inv_id, show (c' ≪≫ c.symm).hom = a • 𝟙 U from ha, h]
    simp
  · rw [← cancel_mono c.inv, ha]
    simp

/-- With the coupon multiplied by `a` the two-point function on the disc is divided by `a`,
where the vector of a ball is multiplied along with its coupon. -/
theorem isBoundaryPairing_normalisation {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
    {c' : U ≅ U'ᘁ} {a : k}
    (hlin : ∀ (S : DecoratedSurface C) (coord : S.surface.carrier → Fin 1 × (ℝ × ℝ × ℝ))
      (B' : DecoratedCobordism DecoratedSurface.empty S),
      IsArcBalls coord (fun _ b => bif b then U else U') (fun _ => c'.hom) B' →
        ∃ B, IsArcBalls coord (fun _ b => bif b then U else U') (fun _ => c.hom) B ∧
          fillingVector Z.map Z.unit B' = a • fillingVector Z.map Z.unit B)
    {P P' : boundaryFields k M N U →ₗ[k] boundaryFields k N M U' →ₗ[k] k}
    (h : IsBoundaryPairing Z c P) (h' : IsBoundaryPairing Z c' P') : P = a • P' := by
  refine LinearMap.ext fun ψ => LinearMap.ext fun ψ' => ?_
  obtain ⟨⟨_, _, _, ⟨T, D, v, coord, B', hv, hc, hB', hx⟩, hne⟩, hall⟩ := h' ψ ψ'
  cases hx
  obtain ⟨B, hB, e⟩ := hlin _ coord B' hB'
  have h1 := hall _ _ _ ⟨T, D, v, coord, B', hv, hc, hB', rfl⟩
  have h2 := (h ψ ψ').2 _ _ _ ⟨T, D, v, coord, B, hv, hc, hB, rfl⟩
  rw [e] at hne h1
  rw [h2, smul_smul, mul_comm] at h1
  exact smul_left_injective k (fun h0 => hne (by rw [h0, smul_zero])) h1

end Source

section Sheets

open FurtherTheory.TwoPoint

variable {J : Type} {X : WorldSheet k A} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'}

omit [RightRigidCategory C] in
/-- The insertion points and sheets: the double of a two-point sphere has at the pole `b` of
sphere `n` a mark with the colour that the arc there is given, so `i`, `i'` above and `j`, `j'`
below. -/
theorem sphereColour_double {T : TwoPointSphere A i j i' j' φ φ'} {D : Double T.sheet}
    {coord : D.surface.surface.carrier → Fin 2 × (ℝ × ℝ × ℝ)}
    (hco : IsSphereDoubleCoord T D coord) (n : Fin 2) (b : Bool) :
    ∃ q ∈ D.surface.marks, coord q.pt = (n, pole b) ∧
      q.colour = sphereColour i j i' j' n b := by
  obtain ⟨q, hq, hpt, hcol⟩ := sphere_colour hco n b
  exact ⟨q, hq, hpt, hcol.trans (by fin_cases n <;> rfl)⟩

/-- What fails: any other colouring of two balls with arcs over such a double; in particular one
with the sheets of `i` and `j` exchanged. -/
theorem sphereColour_forced {T : TwoPointSphere A i j i' j' φ φ'} {D : Double T.sheet}
    {coord : D.surface.surface.carrier → Fin 2 × (ℝ × ℝ × ℝ)}
    (hco : IsSphereDoubleCoord T D coord) {colour : Fin 2 → Bool → C}
    {coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ}
    {B : DecoratedCobordism DecoratedSurface.empty D.surface}
    (hB : IsArcBalls coord colour coupon B) : colour = sphereColour i j i' j' :=
  funext fun n => funext fun b =>
    (colour_unique_sphere hco hB n b).trans (by fin_cases n <;> rfl)

/-- What fails: a ball over the double of a two-point disc whose arc starts at the first field
with another colour than `U`, or at the second with another than `U'`. -/
theorem discColour_forced {T : TwoPointDisc A M N U U' ψ ψ'} {D : Double T.sheet}
    {coord : D.surface.surface.carrier → Fin 1 × (ℝ × ℝ × ℝ)}
    (hco : IsDiscDoubleCoord T D coord) {colour : Fin 1 → Bool → C}
    {coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ}
    {B : DecoratedCobordism DecoratedSurface.empty D.surface}
    (hB : IsArcBalls coord colour coupon B) : colour = fun _ b => bif b then U else U' :=
  funext fun n => funext fun b => by
    rw [Subsingleton.elim n 0]
    exact colour_unique_disc hco hB b

/-- Only balls read by the prescribed coordinates count: where no coordinates are prescribed
there is no pair. -/
theorem ballPairs_false {D : Double X} {colour : J → Bool → C}
    {coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ} :
    ballPairs map unit D (fun _ => False) colour coupon = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, h, _⟩ => h

/-- An example, in every theory: every two bulk fields sit on the round sphere, whose double, read
as prescribed, is filled by two balls with `i`, `i'` and `e` over the upper and `j`, `j'` and `e'`
over the lower sheet, and by balls of no other colours; the vector of every cobordism of the
construction there is the two-point function times that of these balls. -/
theorem isBulkPairing_round {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d) (e : i ≅ i'ᘁ)
    (e' : j ≅ j'ᘁ) (φ : bulkFields k A i j) (φ' : bulkFields k A i' j') :
    ∃ (T : TwoPointSphere A i j i' j' φ φ') (D : Double T.sheet)
      (coord : D.surface.surface.carrier → Fin 2 × (ℝ × ℝ × ℝ))
      (B : DecoratedCobordism DecoratedSurface.empty D.surface),
      IsSphereDoubleCoord T D coord ∧
        IsArcBalls coord (sphereColour i j i' j') (sphereCoupon e e') B ∧
        (∀ colour coupon B', IsArcBalls coord colour coupon B' →
          colour = sphereColour i j i' j') ∧
        ∀ W, IsFRSCobordism D W →
          (spherePairs Z.map Z.unit e e' φ φ').Nonempty ∧
            ∀ P, IsBulkPairing Z e e' P →
              fillingVector Z.map Z.unit W = P φ φ' • fillingVector Z.map Z.unit B := by
  let l : Bool → C := fun b => bif b then i else i'
  let r : Bool → C := fun b => bif b then j else j'
  let f : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A := fun | true => φ.1 | false => φ'.1
  have hf : ∀ b, f b ∈ bulkFields k A (l b) (r b) := fun | true => φ.2 | false => φ'.2
  obtain ⟨B, hB⟩ := exists_isArcBalls_turnedSphereDouble (l := l) (r := r) f hf (sphereCoupon e e')
  have hc := isSphereDoubleCoord_turned (l := l) (r := r) f hf
  have hx := fun W (hW : IsFRSCobordism (turnedSphereDouble f hf) W) =>
    (⟨RoundSheets.sphereTwoPoint f hf, turnedSphereDouble f hf, _, turnedCoord, B, ⟨W, hW, rfl⟩,
      hc, hB, rfl⟩ : (⟨_, fillingVector Z.map Z.unit W, fillingVector Z.map Z.unit B⟩ :
        Σ S, Z.obj S × Z.obj S) ∈ spherePairs Z.map Z.unit e e' φ φ')
  exact ⟨RoundSheets.sphereTwoPoint f hf, turnedSphereDouble f hf, turnedCoord, B, hc, hB,
    fun _ _ _ hB' => sphereColour_forced hc hB',
    fun W hW => ⟨⟨_, hx W hW⟩, fun P h => (h φ φ').2 _ _ _ (hx W hW)⟩⟩

/-- What fails: in a theory whose fillings all have the vector `0` there is no two-point function,
as the vectors of the balls must not be `0`. -/
theorem not_isPairing_of_vanishing {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
    (hZ : ∀ S (W : DecoratedCobordism DecoratedSurface.empty S),
      fillingVector Z.map Z.unit W = 0) {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ} {c : U ≅ U'ᘁ}
    (P : bulkFields k A i j →ₗ[k] bulkFields k A i' j' →ₗ[k] k)
    (Q : boundaryFields k M N U →ₗ[k] boundaryFields k N M U' →ₗ[k] k) :
    ¬ IsBulkPairing Z e e' P ∧ ¬ IsBoundaryPairing Z c Q := by
  constructor <;> intro h <;>
    obtain ⟨⟨_, _, _, ⟨_, _, _, _, B, -, -, -, hx⟩, hne⟩, -⟩ := h 0 0 <;> cases hx <;>
    exact hne (hZ _ B)

end Sheets

section Three

open FurtherTheory.TwoPoint TensorCat

attribute [local instance] FrobeniusObj.instTensorUnit

/-- An example of the source's kind: the category of three lines is modular, its unit is special
symmetric Frobenius, the labels are simple, distinct and dual to each other, and there are
boundary fields of both types other than `0`. -/
theorem three_setting :
    IsModular ℂ (VecG.twist VecG.cyclicThreeComplex) ∧
      IsSpecialSymmetricFrobenius ℂ (VecG.twist VecG.cyclicThreeComplex) (𝟙_ Three) ∧
      Simple label ∧ Simple partner ∧ label ≠ partner ∧ Nonempty (label ≅ partnerᘁ) ∧
      (∃ ψ : boundaryFields ℂ (unitMod (𝟙_ Three)) (unitMod label) label, ψ ≠ 0) ∧
      ∃ ψ' : boundaryFields ℂ (unitMod label) (unitMod (𝟙_ Three)) partner, ψ' ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := label_spec
  refine ⟨VecG.isModular_cyclicThreeComplex,
    TensorCat.SpecialFrobeniusSanity.unit_isSpecialSymmetricFrobenius
      VecG.isModular_cyclicThreeComplex.1.2, h1, h2, h3, h4,
    ⟨⟨(λ_ label).hom, mem_boundaryFields_unitMod _⟩, fun h => id_nonzero label ?_⟩,
    ⟨⟨ε_ partner partnerᘁ, mem_boundaryFields_unitMod _⟩, fun h => ?_⟩⟩
  · rw [← (λ_ label).inv_hom_id,
      show (λ_ label).hom = 0 from congrArg Subtype.val h, Limits.comp_zero]
  · have h0 : VecG.mat (ε_ partner partnerᘁ) (PUnit.unit, PUnit.unit) PUnit.unit = 0 := by
      rw [show ε_ partner partnerᘁ = 0 from congrArg Subtype.val h]
      rfl
    rw [VecG.mat_rightEv, if_pos rfl] at h0
    exact Units.ne_zero _ h0

/-- In every theory of three lines all fields have their disc, cobordism and ball, so the
conditions on the two-point function are not empty; and with the two labels exchanged no ball
fills the double. -/
theorem three_discPairs {θ : 𝟭 Three ≅ 𝟭 Three} {d : ℂ} (Z : RTTheory ℂ θ d)
    {M N : Mod Three (𝟙_ Three)} (c : label ≅ partnerᘁ)
    (ψ : boundaryFields ℂ M N label) (ψ' : boundaryFields ℂ N M partner) :
    (discPairs Z.map Z.unit c ψ ψ').Nonempty ∧
      ∀ (T : TwoPointDisc (𝟙_ Three) N M partner label ψ' ψ) (D : Double T.sheet) coord
        (B : DecoratedCobordism DecoratedSurface.empty D.surface),
        IsDiscDoubleCoord T D coord →
          ¬ IsArcBalls coord (fun _ b => bif b then label else partner) (fun _ => c.hom) B :=
  ⟨discPairs_nonempty ψ ψ', fun _ _ _ _ hco hB =>
    label_spec.2.2.1 (congrFun (congrFun (discColour_forced hco hB) 0) true)⟩

/-- In three lines the sheets of a sphere are told apart: with labels `(label, partner)` at the
north and their duals at the south pole no balls with the two sheets exchanged fill the double. -/
theorem three_sheets {φ : bulkFields ℂ (𝟙_ Three) label partner}
    {φ' : bulkFields ℂ (𝟙_ Three) partner label}
    (T : TwoPointSphere (𝟙_ Three) label partner partner label φ φ') (D : Double T.sheet)
    {coord : D.surface.surface.carrier → Fin 2 × (ℝ × ℝ × ℝ)}
    (hco : IsSphereDoubleCoord T D coord)
    {coupon : ∀ n, sphereColour partner label label partner n true ⟶
      (sphereColour partner label label partner n false)ᘁ}
    (B : DecoratedCobordism DecoratedSurface.empty D.surface) :
    ¬ IsArcBalls coord (sphereColour partner label label partner) coupon B := fun hB =>
  label_spec.2.2.1 (congrFun (congrFun (sphereColour_forced hco hB) 0) true).symm

/-- Pairings in three lines: between the distinct simple labels there are boundary fields other
than `0` whose flat disc has, in every theory, a cobordism and a ball, and the two-point function
is read on them. -/
theorem isBoundaryPairing_three :
    ∃ (ψ : boundaryFields ℂ (unitMod label) (unitMod (𝟙_ Three)) partner)
      (ψ' : boundaryFields ℂ (unitMod (𝟙_ Three)) (unitMod label) label),
      ψ ≠ 0 ∧ ψ' ≠ 0 ∧ label ≠ partner ∧ Nonempty (partner ≅ labelᘁ) ∧
        ∀ (θ : 𝟭 Three ≅ 𝟭 Three) (d : ℂ) (Z : RTTheory ℂ θ d) (c : partner ≅ labelᘁ),
          ∃ W B, IsFRSCobordism (TwoPointDisc.flatTurned ψ ψ') W ∧
            IsArcBalls (fun s => ((0 : Fin 1), RoundSheets.spacePoint (FlatDisc.turn s)))
              (fun _ b => bif b then partner else label) (fun _ => c.hom) B ∧
            ∀ P, IsBoundaryPairing Z c P →
              fillingVector Z.map Z.unit W = P ψ ψ' • fillingVector Z.map Z.unit B := by
  obtain ⟨-, -, -, -, h3, -, ⟨ψ', hψ'⟩, ⟨ψ, hψ⟩⟩ := three_setting
  refine ⟨ψ, ψ', hψ, hψ', h3, ⟨Iso.refl _⟩, fun θ d Z c => ?_⟩
  obtain ⟨W, hW⟩ := TwoPointDisc.exists_isFRSCobordism_flat ψ ψ'
  obtain ⟨B, hB⟩ := FlatDisc.exists_isArcBalls_turnedDouble
    (fun b => bif b then unitMod label else unitMod (𝟙_ Three))
    (c := fun b => bif b then partner else label) (fun | true => ψ.1 | false => ψ'.1)
    (fun | true => ψ.2 | false => ψ'.2) c.hom
  exact ⟨W, B, hW, hB, fun P h => (h ψ ψ').2 _ _ _ ⟨TwoPointDisc.flat ψ ψ',
    TwoPointDisc.flatTurned ψ ψ', _, _, B, ⟨W, hW, rfl⟩, TwoPointDisc.isDiscDoubleCoord_turned,
    hB, rfl⟩⟩

/-- Pairings in three lines on the sphere: there is a bulk field other than `0` for the distinct
simple labels, its round double is filled by balls with `label` above and `partner` below, by none
with the sheets exchanged, and the two-point function is read on them. -/
theorem isBulkPairing_three :
    ∃ φ : bulkFields ℂ (𝟙_ Three) label partner, φ ≠ 0 ∧ label ≠ partner ∧
      Nonempty (label ≅ partnerᘁ) ∧ Nonempty (partner ≅ labelᘁ) ∧
      ∀ (θ : 𝟭 Three ≅ 𝟭 Three) (d : ℂ) (Z : RTTheory ℂ θ d) (e : label ≅ partnerᘁ)
        (e' : partner ≅ labelᘁ) (φ' : bulkFields ℂ (𝟙_ Three) partner label),
        ∃ (T : TwoPointSphere (𝟙_ Three) label partner partner label φ φ') (D : Double T.sheet)
          (coord : D.surface.surface.carrier → Fin 2 × (ℝ × ℝ × ℝ))
          (B : DecoratedCobordism DecoratedSurface.empty D.surface),
          IsArcBalls coord (sphereColour label partner partner label) (sphereCoupon e e') B ∧
          (∀ coupon B', ¬ IsArcBalls coord (sphereColour partner label label partner) coupon B') ∧
          ∀ W, IsFRSCobordism D W → ∀ P, IsBulkPairing Z e e' P →
            fillingVector Z.map Z.unit W = P φ φ' • fillingVector Z.map Z.unit B := by
  refine ⟨⟨(ρ_ label).hom ▷ partner ≫ ε_ partner partnerᘁ, mem_bulkFields_unit _⟩, fun h => ?_,
    label_spec.2.2.1, label_spec.2.2.2, ⟨Iso.refl _⟩, fun θ d Z e e' φ' => ?_⟩
  · have h0 : (ρ_ label).hom ▷ partner ≫ ε_ partner partnerᘁ = 0 := congrArg Subtype.val h
    rw [← cancel_epi ((ρ_ label).inv ▷ partner), inv_hom_whiskerRight_assoc,
      Limits.comp_zero] at h0
    have h1 : VecG.mat (ε_ partner partnerᘁ) (PUnit.unit, PUnit.unit) PUnit.unit = 0 := by
      rw [h0]
      rfl
    rw [VecG.mat_rightEv, if_pos rfl] at h1
    exact Units.ne_zero _ h1
  · obtain ⟨T, D, coord, B, hco, hB, -, hW⟩ := isBulkPairing_round Z e e' _ φ'
    exact ⟨T, D, coord, B, hB, fun _ B' => three_sheets T D hco B', fun W hW' => (hW W hW').2⟩

end Three

section Scalar

open TensorCat ScalarPoint FurtherTheory.TwoPoint

variable {q : Type} [Field q]

variable {a : ScalarPoint q}

theorem scalar_hom_ne_zero {U V : ScalarPoint q} (e : U ≅ V) : scalar e.hom ≠ 0 := fun h => by
  have h1 : scalar e.hom * scalar e.inv = (1 : q) := congrArg scalar e.hom_inv_id
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

section Numbers

variable {obj : DecoratedSurface (ScalarPoint q) → ModuleCat.{0} q}
  {map : ∀ {S T : DecoratedSurface (ScalarPoint q)}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {unit : 𝟙_ (ModuleCat.{0} q) ≅ obj DecoratedSurface.empty} {f : ∀ S, obj S →ₗ[q] q}

/-- Where functionals read the vector of a filling as the product of the numbers on its coupons,
they read a correlator of a two-point sphere as the product of the fields and the two balls as
the product of the numbers on the arcs. -/
theorem spherePairs_numbers {i j : ScalarPoint q} {e : i ≅ iᘁ} {e' : j ≅ jᘁ}
    (hf : ∀ S (W : DecoratedCobordism DecoratedSurface.empty S),
      f S (fillingVector map unit W) = ScalarTheory.couponNumber W)
    {φ φ' : bulkFields q a i j} {S : DecoratedSurface (ScalarPoint q)} {v w : obj S}
    (hx : (⟨S, (v, w)⟩ : Σ S, obj S × obj S) ∈ spherePairs (A := a) map unit e e' φ φ') :
    f S v = scalar φ.1 * scalar φ'.1 ∧ f S w = scalar e.hom * scalar e'.hom := by
  obtain ⟨T, D, v', coord, B, ⟨M, hM, rfl⟩, -, hB, hx⟩ := hx
  cases hx
  have he := T.isEmpty_bdry
  rw [hf, hf, ScalarTheory.couponNumber_eq_prod hM, couponNumber_isArcBalls hB,
    ← T.bulkEquiv.prod_comp, Fintype.prod_bool, Fin.prod_univ_two, Fintype.prod_empty,
    _root_.mul_one]
  exact ⟨congrArg₂ (· * ·) (congrArg (fun f => scalar f.hom) T.upper_field.2.2)
    (congrArg (fun f => scalar f.hom) T.lower_field.2.2), rfl⟩

/-- Likewise on the disc. -/
theorem discPairs_numbers {M : Mod (ScalarPoint q) a} {U : ScalarPoint q} {e : U ≅ Uᘁ}
    (hf : ∀ S (W : DecoratedCobordism DecoratedSurface.empty S),
      f S (fillingVector map unit W) = ScalarTheory.couponNumber W)
    {ψ ψ' : boundaryFields q M M U} {S : DecoratedSurface (ScalarPoint q)} {v w : obj S}
    (hx : (⟨S, (v, w)⟩ : Σ S, obj S × obj S) ∈
      discPairs (M := M) (N := M) map unit e ψ ψ') :
    f S v = scalar ψ.1 * scalar ψ'.1 ∧ f S w = scalar e.hom := by
  obtain ⟨T, D, v', coord, B, ⟨W, hW, rfl⟩, -, hB, hx⟩ := hx
  cases hx
  have he := T.isEmpty_bulk
  rw [hf, hf, ScalarTheory.couponNumber_eq_prod hW, couponNumber_isArcBalls hB,
    ← T.bdryEquiv.prod_comp, Fintype.prod_bool, Fin.prod_univ_one, Fintype.prod_empty,
    _root_.one_mul]
  exact ⟨congrArg₂ (· * ·) (congrArg (fun f => scalar f.hom) T.upper_field.2.2.2)
    (congrArg (fun f => scalar f.hom) T.lower_field.2.2.2), rfl⟩

end Numbers

variable {θ : 𝟭 (ScalarPoint q) ≅ 𝟭 (ScalarPoint q)} {d : q} {Z : RTTheory q θ d}
  {f : ∀ S, Z.obj S →ₗ[q] q}

/-- A value: over the scalars, in a theory in which functionals read a filling as the product of
the numbers on its coupons, the two-point function on the sphere is the product of the fields
divided by the numbers on the two arcs, and only the field `0` pairs to `0` with every field, in
either place. -/
theorem isBulkPairing_scalar (hf : ∀ S (W : DecoratedCobordism DecoratedSurface.empty S),
      f S (fillingVector Z.map Z.unit W) = ScalarTheory.couponNumber W)
    {i j : ScalarPoint q} {e : i ≅ iᘁ} {e' : j ≅ jᘁ}
    {P : bulkFields q a i j →ₗ[q] bulkFields q a i j →ₗ[q] q} (h : IsBulkPairing Z e e' P)
    (φ : bulkFields q a i j) :
    (∀ φ', P φ φ' * (scalar e.hom * scalar e'.hom) = scalar φ.1 * scalar φ'.1) ∧
      (φ = 0 ↔ ∀ φ', P φ φ' = 0) ∧ (φ = 0 ↔ ∀ φ', P φ' φ = 0) := by
  have hval : ∀ φ φ', P φ φ' * (scalar e.hom * scalar e'.hom) = scalar φ.1 * scalar φ'.1 := by
    intro φ φ'
    obtain ⟨⟨S, v, w, hx, -⟩, hall⟩ := h φ φ'
    obtain ⟨h1, h2⟩ := spherePairs_numbers hf hx
    rw [← h1, ← h2, hall _ _ _ hx, map_smul, smul_eq_mul]
  have key : P φ φ = 0 → φ = 0 := fun h0 => Subtype.ext
    (scalar.injective (mul_self_eq_zero.1 ((hval φ φ).symm.trans (by rw [h0, zero_mul]))))
  exact ⟨hval φ, ⟨fun e φ' => by simp [e], fun h0 => key (h0 φ)⟩,
    ⟨fun e φ' => by simp [e], fun h0 => key (h0 φ)⟩⟩

/-- The normalisation: over the scalars, when every two fields have a sheet with a correlator and
balls, the products of the fields divided by the numbers on the two arcs are exactly the
coefficient forms of the numbers on the coupons; they are the only two-point function of a theory
that reads fillings by these numbers. -/
theorem isBulkPairing_scalar_iff {i j : ScalarPoint q} (e : i ≅ iᘁ) (e' : j ≅ jᘁ)
    {P : bulkFields q a i j →ₗ[q] bulkFields q a i j →ₗ[q] q}
    (hne : ∀ φ φ', (spherePairs (A := a) ScalarTheory.map ScalarTheory.unit e e' φ φ').Nonempty) :
    (IsCoefficientForm (H := fun S => (ScalarTheory.obj S : Type)) P
        (spherePairs ScalarTheory.map ScalarTheory.unit e e') ↔
      ∀ φ φ', P φ φ' * (scalar e.hom * scalar e'.hom) = scalar φ.1 * scalar φ'.1) ∧
      ((∀ S (W : DecoratedCobordism DecoratedSurface.empty S),
          f S (fillingVector Z.map Z.unit W) = ScalarTheory.couponNumber W) →
        IsBulkPairing Z e e' P →
          IsCoefficientForm (H := fun S => (ScalarTheory.obj S : Type)) P
            (spherePairs ScalarTheory.map ScalarTheory.unit e e')) := by
  have hv : ∀ φ φ' S v w, (⟨S, (v, w)⟩ : Σ S, ScalarTheory.obj S × ScalarTheory.obj S) ∈
      spherePairs (A := a) ScalarTheory.map ScalarTheory.unit e e' φ φ' →
        v = scalar φ.1 * scalar φ'.1 ∧ w = scalar e.hom * scalar e'.hom := fun φ φ' S v w hx =>
    spherePairs_numbers (f := fun _ => LinearMap.id)
      (fun S W => ScalarTheory.fillingVector_eq W) hx
  suffices key : _ from
    ⟨key, fun hf h => key.2 fun φ => (isBulkPairing_scalar hf h φ).1⟩
  refine ⟨fun h φ φ' => ?_, fun h φ φ' => ⟨?_, fun S v w hx => ?_⟩⟩
  · obtain ⟨⟨S, v, w, hx, -⟩, hall⟩ := h φ φ'
    obtain ⟨rfl, rfl⟩ := hv φ φ' S v w hx
    exact (hall _ _ _ hx).symm
  · obtain ⟨⟨S, v, w⟩, hx⟩ := hne φ φ'
    refine ⟨S, v, w, hx, ?_⟩
    rw [(hv φ φ' S v w hx).2]
    exact mul_ne_zero (scalar_hom_ne_zero e) (scalar_hom_ne_zero e')
  · obtain ⟨rfl, rfl⟩ := hv φ φ' S v w hx
    exact (h φ φ').symm

/-- An example: over the scalars, with the numbers on the coupons multiplied, the product of two
fields divided by the number on the arc is the two-point function on the disc; it is not `0`, only
the field `0` pairs to `0` with every field, and it is the two-point function of every theory that
reads fillings by these numbers. -/
theorem exists_isBoundaryPairing_scalar {M : Mod (ScalarPoint q) a} {U : ScalarPoint q}
    (e : U ≅ Uᘁ) :
    ∃ P : boundaryFields q M M U →ₗ[q] boundaryFields q M M U →ₗ[q] q,
      IsCoefficientForm (H := fun S => (ScalarTheory.obj S : Type)) P
          (discPairs ScalarTheory.map ScalarTheory.unit e) ∧
        (∀ ψ ψ', P ψ ψ' * scalar e.hom = scalar ψ.1 * scalar ψ'.1) ∧ P ≠ 0 ∧
          (∀ ψ, ψ = 0 ↔ ∀ ψ', P ψ ψ' = 0) ∧
          ∀ (θ : 𝟭 (ScalarPoint q) ≅ 𝟭 (ScalarPoint q)) (d : q) (Z : RTTheory q θ d)
            (f : ∀ S, Z.obj S →ₗ[q] q),
            (∀ S (W : DecoratedCobordism DecoratedSurface.empty S),
              f S (fillingVector Z.map Z.unit W) = ScalarTheory.couponNumber W) →
            ∀ P', IsBoundaryPairing Z e P' → P' = P := by
  have he : scalar e.hom ≠ 0 := scalar_hom_ne_zero e
  let P : boundaryFields q M M U →ₗ[q] boundaryFields q M M U →ₗ[q] q :=
    LinearMap.mk₂ q (fun ψ ψ' => (scalar e.hom)⁻¹ * (scalar ψ.1 * scalar ψ'.1))
      (fun x y z => by simp; ring)
      (fun r x y => show (scalar e.hom)⁻¹ * ((r * scalar x.1) * scalar y.1) =
        r * ((scalar e.hom)⁻¹ * (scalar x.1 * scalar y.1)) by ring)
      (fun x y z => by simp; ring)
      (fun r x y => show (scalar e.hom)⁻¹ * (scalar x.1 * (r * scalar y.1)) =
        r * ((scalar e.hom)⁻¹ * (scalar x.1 * scalar y.1)) by ring)
  have hval : ∀ ψ ψ', P ψ ψ' * scalar e.hom = scalar ψ.1 * scalar ψ'.1 := fun ψ ψ' => by
    show (scalar e.hom)⁻¹ * (scalar ψ.1 * scalar ψ'.1) * scalar e.hom = _
    field_simp
  let one : boundaryFields q M M U := ⟨scalar.symm 1, hom_ext (by simp [mul_comm])⟩
  have hone : scalar one.1 = 1 := scalar.apply_symm_apply 1
  have hv : ∀ ψ ψ' S v w, (⟨S, (v, w)⟩ : Σ S, ScalarTheory.obj S × ScalarTheory.obj S) ∈
      discPairs (M := M) (N := M) ScalarTheory.map ScalarTheory.unit e ψ ψ' →
        v = scalar ψ.1 * scalar ψ'.1 ∧ w = scalar e.hom := fun ψ ψ' S v w hx =>
    discPairs_numbers (f := fun _ => LinearMap.id)
      (fun S W => ScalarTheory.fillingVector_eq W) hx
  refine ⟨P, fun ψ ψ' => ⟨?_, fun S v w hx => ?_⟩, hval, fun h => ?_,
    fun ψ => ⟨fun h ψ' => by simp [h], fun h => Subtype.ext (hom_ext ?_)⟩,
    fun θ d Z f hf P' hP' => LinearMap.ext fun ψ => LinearMap.ext fun ψ' => ?_⟩
  · obtain ⟨⟨S, v, w⟩, hx⟩ := discPairs_nonempty (map := ScalarTheory.map)
      (unit := ScalarTheory.unit) (e := e) ψ ψ'
    refine ⟨S, v, w, hx, ?_⟩
    rw [(hv ψ ψ' S v w hx).2]
    exact he
  · obtain ⟨rfl, rfl⟩ := hv ψ ψ' S v w hx
    exact (hval ψ ψ').symm
  · have h1 := hval one one
    rw [h, LinearMap.zero_apply, LinearMap.zero_apply, zero_mul, hone, _root_.one_mul] at h1
    exact zero_ne_one h1
  · have h1 := hval ψ one
    rw [h one, zero_mul, hone, _root_.mul_one] at h1
    simpa using h1.symm
  · obtain ⟨⟨S, v, w, hx, -⟩, hall⟩ := hP' ψ ψ'
    obtain ⟨h1, h2⟩ := discPairs_numbers hf hx
    refine mul_right_cancel₀ he ((Eq.trans ?_ h1).trans (hval ψ ψ').symm)
    rw [← h2, hall _ _ _ hx, map_smul, smul_eq_mul]

/-- What fails: over the scalars the bilinear form `0` is no two-point function on the disc of a
theory that reads fillings by the numbers on the coupons. -/
theorem not_isBoundaryPairing_scalar_zero
    (hf : ∀ S (W : DecoratedCobordism DecoratedSurface.empty S),
      f S (fillingVector Z.map Z.unit W) = ScalarTheory.couponNumber W)
    {M : Mod (ScalarPoint q) a} {U : ScalarPoint q} (e : U ≅ Uᘁ) :
    ¬ IsBoundaryPairing Z e
      (0 : boundaryFields q M M U →ₗ[q] boundaryFields q M M U →ₗ[q] q) := fun h => by
  obtain ⟨P, -, -, hP, -, hZ⟩ := exists_isBoundaryPairing_scalar (M := M) e
  exact hP (hZ θ d Z f hf 0 h).symm

/-- The coupons: over the scalars the ball of the upper sheet has the number of `e` and that of
the lower sheet the number of `e'`. -/
theorem scalar_sphereCoupon {i j i' j' : ScalarPoint q} (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) :
    scalar (sphereCoupon e e' 0) = scalar e.hom ∧
      scalar (sphereCoupon e e' 1) = scalar e'.hom :=
  ⟨rfl, rfl⟩

/-- Over the scalars the space of each double is a line with the ball as basis, and the
coordinate of the correlator on the disc is the product of the fields over the number on the
arc, as in the source's definition. -/
theorem discPairs_scalar_basis {M : Mod (ScalarPoint q) a} {U : ScalarPoint q} (e : U ≅ Uᘁ)
    {ψ ψ' : boundaryFields q M M U} {S : DecoratedSurface (ScalarPoint q)}
    {v w : ScalarTheory.obj S} (hx : (⟨S, (v, w)⟩ : Σ S, ScalarTheory.obj S × ScalarTheory.obj S) ∈
      discPairs (M := M) (N := M) ScalarTheory.map ScalarTheory.unit e ψ ψ') :
    ∃ β : Module.Basis (Fin 1) q (ScalarTheory.obj (k := q) S), β 0 = w ∧
      β.repr v 0 * scalar e.hom = scalar ψ.1 * scalar ψ'.1 := by
  obtain ⟨h1, h2⟩ := discPairs_numbers (f := fun _ => LinearMap.id)
    (fun S W => ScalarTheory.fillingVector_eq W) hx
  let β : Module.Basis (Fin 1) q q :=
    (Module.Basis.singleton (Fin 1) q).unitsSMul fun _ => Units.mk0 _ (scalar_hom_ne_zero e)
  have hβ : β 0 = scalar e.hom := by simp [β, Module.Basis.unitsSMul_apply, Units.smul_def]
  refine ⟨β, hβ.trans h2.symm, ?_⟩
  have h3 := (β.sum_repr v).symm
  rw [Fin.sum_univ_one, hβ] at h3
  exact h3.symm.trans h1

end Scalar

end DefectTQFT.FRS.TwoPointTest

end
