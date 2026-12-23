import Canon.AlgebraicTopology.FactorizationHomology.Interval
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex

open CategoryTheory MonoidalCategory MonObj MonoidalOpposite AssocRL

noncomputable section

namespace IntervalSanity

/-- Reversal changes the orientation sign at every point.
Catalogue: qt-def-category-of-oriented-1-manifolds-with-boundary-mfld-or-1. -/
theorem reverse_sign_ne {n : ℕ} [NeZero n] (M : OrientedMfldBd n) (x : M.carrier) :
    M.reverse.orientation.sign x ≠ M.orientation.sign x := by
  have h := M.orientation.sign_ne_zero x
  change -M.orientation.sign x ≠ _
  revert h
  generalize M.orientation.sign x = s
  cases s <;> decide

/-- Reversal is an involution: `(M.reverse).reverse = M`.
Catalogue: qt-def-category-of-oriented-1-manifolds-with-boundary-mfld-or-1. -/
theorem reverse_reverse {n : ℕ} [NeZero n] (M : OrientedMfldBd n) : M.reverse.reverse = M := by
  obtain ⟨M, o⟩ := M
  change (⟨M, o.neg.neg⟩ : OrientedMfldBd n) = ⟨M, o⟩
  congr 1
  cases o
  simp only [SmoothMfldBd.Orientation.neg, neg_neg]

/-- `ℝ_{≤0}` and `ℝ_{≥0}` have opposite orientations at every point.
Catalogue: qt-def-disk-category-of-oriented-1-manifolds-with-boundary-disk-or. -/
theorem reverseHalfSpace_sign_ne (x : EuclideanHalfSpace 1) :
    (BdDisc.reverseHalfSpace 1).obj.orientation.sign x ≠
      (BdDisc.halfSpace 1).obj.orientation.sign x :=
  reverse_sign_ne (OrientedMfldBd.halfSpace 1) x

/-- `ℝ_{≤0}` has the same underlying manifold with boundary as `ℝ_{≥0}`.
Catalogue: qt-def-disk-category-of-oriented-1-manifolds-with-boundary-disk-or. -/
theorem reverseHalfSpace_toSmoothMfldBd :
    (BdDisc.reverseHalfSpace 1).obj.toSmoothMfldBd = (BdDisc.halfSpace 1).obj.toSmoothMfldBd :=
  rfl

/-- `ℝ_{≤0}` and `ℝ_{≥0}` are different objects of `Disk^{∂,or}_1`.
Catalogue: qt-def-disk-category-of-oriented-1-manifolds-with-boundary-disk-or. -/
theorem reverseHalfSpace_ne_halfSpace : BdDisc.reverseHalfSpace 1 ≠ BdDisc.halfSpace 1 := by
  intro h
  have key : ∀ X Y : BdDisc 1, X = Y → HEq X.obj.orientation.sign Y.obj.orientation.sign := by
    rintro _ _ rfl; rfl
  have e : (BdDisc.reverseHalfSpace 1).obj.orientation.sign =
      (BdDisc.halfSpace 1).obj.orientation.sign :=
    eq_of_heq (key _ _ h)
  exact reverse_sign_ne (OrientedMfldBd.halfSpace 1) (default : EuclideanHalfSpace 1)
    (congrFun e (default : EuclideanHalfSpace 1))

/-- With only `M`-inputs, `Assoc^RL(σ, M)` is the set of all linear orders (`Ass`).
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem multimorphism_M_equiv {I : Type} [Finite I] (σ : I → Color) (h : ∀ i, σ i = .M) :
    Nonempty (Multimorphism σ .M ≃ LinearOrder I) :=
  ⟨Equiv.subtypeUnivEquiv fun _ => h⟩

/-- No multimorphism into `M` has an `L`-input.
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem isEmpty_L_to_M : IsEmpty (Multimorphism ![Color.L] .M) :=
  ⟨fun f => absurd (f.2 0) (by decide)⟩

/-- Into `R`, the `R`-input is the minimum, not the maximum.
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem admissible_R_min :
    Admissible ![Color.R, Color.M] .R (fun i j : Fin 2 => i ≤ j) ∧
      ¬ Admissible ![Color.R, Color.M] .R (fun i j : Fin 2 => j ≤ i) := by
  simp only [Admissible]; decide

/-- Into `L`, the `L`-input is the maximum, not the minimum.
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem admissible_L_max :
    Admissible ![Color.M, Color.L] .L (fun i j : Fin 2 => i ≤ j) ∧
      ¬ Admissible ![Color.M, Color.L] .L (fun i j : Fin 2 => j ≤ i) := by
  simp only [Admissible]; decide

/-- There is a nullary operation `∅ → R` (the point `1 → P`).
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem nonempty_nullary_R : Nonempty (Multimorphism (![] : Fin 0 → Color) .R) :=
  ⟨⟨inferInstance, fun i => i.elim0⟩⟩

/-- On `M`-inputs, composition is concatenation, the lexicographic order on `Σ i, J i`.
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem comp_concat {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (f : Multimorphism (fun _ : I => Color.M) .M)
    (g : ∀ i, Multimorphism (fun _ : J i => Color.M) .M) (p q : Σ i, J i) :
    (letI := (comp f g).1; p ≤ q) ↔
      (letI := f.1; p.1 < q.1) ∨ ∃ h : p.1 = q.1, (letI := (g q.1).1; h ▸ p.2 ≤ q.2) :=
  Sigma.lex_iff

/-- Left unit law: `id_c ∘ f` orders `Σ _ : Unit, I` as `f` orders `I`.
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem comp_id_left {I : Type} [Finite I] {σ : I → Color} {c : Color}
    (f : Multimorphism σ c) (p q : Σ _ : Unit, I) :
    (letI := (comp (AssocRL.id c) fun _ => f).1; p ≤ q) ↔ (letI := f.1; p.2 ≤ q.2) := by
  obtain ⟨⟨⟩, a⟩ := p
  obtain ⟨⟨⟩, b⟩ := q
  refine Sigma.lex_iff.trans ⟨?_, fun h => Or.inr ⟨rfl, h⟩⟩
  rintro (h | ⟨_, h⟩)
  · exact absurd h (lt_irrefl _)
  · exact h

/-- A point marked `R`. -/
def ptR : MarkedFinLinOrd where
  carrier := Unit
  R := Set.univ
  L := ∅
  disjoint := Set.disjoint_empty _
  isBot_of_mem_R _ _ _ := le_of_eq (Subsingleton.elim _ _)
  isTop_of_mem_L _ h := by simp at h

/-- A point marked `L`. -/
def ptL : MarkedFinLinOrd where
  carrier := Unit
  R := ∅
  L := Set.univ
  disjoint := Set.empty_disjoint _
  isBot_of_mem_R _ h := by simp at h
  isTop_of_mem_L _ _ _ := le_of_eq (Subsingleton.elim _ _)

/-- `{r < l}`, the object `[0]` of `Δ^op ⊂ O^RL`. -/
def interval : MarkedFinLinOrd where
  carrier := Fin 2
  R := {0}
  L := {1}
  disjoint := Set.disjoint_singleton.2 (by decide)
  isBot_of_mem_R := by rintro _ rfl b; fin_cases b <;> decide
  isTop_of_mem_L := by rintro _ rfl b; fin_cases b <;> decide

/-- A map of `O^RL` cannot send an `R`-point to an `L`-point.
Catalogue: qt-con-the-ordinary-category-o-rl-of-marked-linear-orders. -/
theorem isEmpty_ptR_ptL : IsEmpty (ptR ⟶ ptL) :=
  ⟨fun f => f.2.1 (Set.mem_univ ())⟩

/-- Test, easiest instance: `[0] = {r < l}` has only the identity endomorphism.
Catalogue: qt-con-the-ordinary-category-o-rl-of-marked-linear-orders. -/
theorem interval_endo_subsingleton : Subsingleton (interval ⟶ interval) := by
  refine ⟨fun f g => Subtype.ext (DFunLike.ext _ _ fun x => ?_)⟩
  have h0 : f.1 (0 : Fin 2) = g.1 (0 : Fin 2) :=
    (f.2.1 (rfl : (0 : Fin 2) ∈ ({0} : Set (Fin 2)))).trans
      (g.2.1 (rfl : (0 : Fin 2) ∈ ({0} : Set (Fin 2)))).symm
  have h1 : f.1 (1 : Fin 2) = g.1 (1 : Fin 2) :=
    (f.2.2 (rfl : (1 : Fin 2) ∈ ({1} : Set (Fin 2)))).trans
      (g.2.2 (rfl : (1 : Fin 2) ∈ ({1} : Set (Fin 2)))).symm
  change Fin 2 at x
  fin_cases x
  exacts [h0, h1]

/-- Some object has an `R`-point strictly below an `L`-point.
Catalogue: qt-con-the-ordinary-category-o-rl-of-marked-linear-orders. -/
theorem exists_R_lt_L : ∃ X : MarkedFinLinOrd, ∃ r ∈ X.R, ∃ l ∈ X.L, r < l :=
  ⟨⟨Fin 2, {0}, {1}, Set.disjoint_singleton.2 (by decide),
    by rintro _ rfl b; fin_cases b <;> decide, by rintro _ rfl b; fin_cases b <;> decide⟩,
    0, rfl, 1, rfl, by decide⟩

/-- `R`-points are minima, not maxima: in `{r < l}` the `R`-point `r` is not a maximum. Catches
the opposite convention (every element of `R` a maximum), which agrees with the right one only on
one-point carriers.
Catalogue: qt-con-the-ordinary-category-o-rl-of-marked-linear-orders. -/
theorem exists_R_not_isTop : ∃ X : MarkedFinLinOrd, ∃ r ∈ X.R, ¬ IsTop r :=
  ⟨interval, (0 : Fin 2), rfl, fun h => (by decide : ¬ (1 : Fin 2) ≤ 0) (h (1 : Fin 2))⟩

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Composition in `Alg_{Assoc^RL}(C)` is componentwise on `(A; P, Q)`.
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem alg_comp_components {X Y Z : Alg C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).alg = f.alg ≫ g.alg ∧ (f ≫ g).right = f.right ≫ g.right ∧
      (f ≫ g).left = f.left ≫ g.left :=
  ⟨rfl, rfl, rfl⟩

/-- The left module of `(A; 1, 1)` is the unit object.
Catalogue: qt-con-augmented-associative-algebras-determine-disk-or-1-algebras. -/
theorem ofAugmented_left_X (X : Over (Mon.trivial C)) :
    ((ofAugmented C).obj X).left.X = 𝟙_ C :=
  rfl

/-- `A` acts on `Q = 1` through the augmentation: `A ⊗ 1 → 1 ⊗ 1 ≅ 1`.
Catalogue: qt-con-augmented-associative-algebras-determine-disk-or-1-algebras. -/
theorem ofAugmented_left_smul (X : Over (Mon.trivial C)) :
    γ[((ofAugmented C).obj X).alg.X, ((ofAugmented C).obj X).left.X] =
      X.hom.hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom :=
  rfl

/-- The right module of `(A; 1, 1)` is the unit object.
Catalogue: qt-con-augmented-associative-algebras-determine-disk-or-1-algebras. -/
theorem ofAugmented_right_X (X : Over (Mon.trivial C)) :
    ((ofAugmented C).obj X).right.X = mop (𝟙_ C) :=
  rfl

/-- Degenerate case: the trivial augmented algebra `𝟙 : 1 → 1` goes to `(1; 1, 1)`, whose
algebra is the trivial monoid.
Catalogue: qt-con-augmented-associative-algebras-determine-disk-or-1-algebras. -/
theorem ofAugmented_trivial :
    ((ofAugmented C).obj (Over.mk (𝟙 (Mon.trivial C)))).alg = Mon.trivial C :=
  rfl

/-- A monoid `M`, as a monoid object of `Type` with its (unique) augmentation `M → 1`. -/
def augmented (M : Type) [Monoid M] : Over (Mon.trivial Type) :=
  Over.mk (Y := MonTypeEquivalenceMon.inverse.obj (MonCat.of M))
    (Mon.Hom.mk' (↾fun _ => PUnit.unit))

/-- The inclusion `ℕ ⊆ ℤ` of multiplicative monoids, a map of augmented monoids. -/
def natToInt : augmented (Multiplicative ℕ) ⟶ augmented (Multiplicative ℤ) :=
  Over.homMk (MonTypeEquivalenceMon.inverse.map
    (MonCat.ofHom (AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ)))) rfl

/-- Inhabitant (primer, Example 3.21): the map of `Assoc^RL`-algebras `(ℕ; 1, 1) → (ℤ; 1, 1)`
induced by the map `ℕ ⊆ ℤ` of augmented monoids.
Catalogue: qt-def-the-colored-operad-assocrl. -/
def algHomNatInt : Alg.Hom ((ofAugmented Type).obj (augmented (Multiplicative ℕ)))
    ((ofAugmented Type).obj (augmented (Multiplicative ℤ))) :=
  (ofAugmented Type).map natToInt

/-- The algebra component of `algHomNatInt` is the cast `ℕ → ℤ`.
Catalogue: qt-con-augmented-associative-algebras-determine-disk-or-1-algebras. -/
theorem algHomNatInt_alg (n : ℕ) :
    algHomNatInt.alg.hom (Multiplicative.ofAdd n) = Multiplicative.ofAdd (n : ℤ) :=
  rfl

/-- The `Assoc^RL`-algebra `(A; A, A)` of a monoid object `A` — `A` as its own right and
left (regular) module, the unit `η` as both nullary operations.
Catalogue: qt-def-the-colored-operad-assocrl. -/
def regularAlg (A : Mon C) : Alg C where
  alg := A
  right := Mod.regular (C := Cᴹᵒᵖ) (mop A.X)
  left := Mod.regular (C := C) A.X
  rightUnit := η[A.X]
  leftUnit := η[A.X]

/-- A map of monoid objects `f : A ⟶ B` as a map of `Assoc^RL`-algebras
`(A; A, A) → (B; B, B)`, acting by `f` on all three components.
Catalogue: qt-def-the-colored-operad-assocrl. -/
def regularAlgHom {A B : Mon C} (f : A ⟶ B) : Alg.Hom (regularAlg A) (regularAlg B) where
  alg := f
  right := f.hom.mop
  left := f.hom
  right_smul := IsMonHom.mul_hom f.hom.mop
  left_smul := IsMonHom.mul_hom f.hom
  rightUnit_comp := IsMonHom.one_hom f.hom
  leftUnit_comp := IsMonHom.one_hom f.hom

/-- `M₂(ℚ)`, the `2 × 2` rational matrices under multiplication, as a monoid object of
`Type`. -/
def matMon : Mon Type :=
  MonTypeEquivalenceMon.inverse.obj (MonCat.of (Matrix (Fin 2) (Fin 2) ℚ))

/-- Model (Definition 3.19: an associative algebra with a unital right and a unital left module):
the `Assoc^RL`-algebra `(M₂(ℚ); M₂(ℚ), M₂(ℚ))` in `Type` — the non-commutative monoid of `2 × 2`
rational matrices acting on itself on both sides, both nullary operations picking `1`.
Catalogue: qt-def-the-colored-operad-assocrl. -/
def matAlg : Alg Type := regularAlg matMon

/-- The algebra of `matAlg` is `M₂(ℚ)` on the nose.
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem matAlg_alg_X : matAlg.alg.X = Matrix (Fin 2) (Fin 2) ℚ := rfl

/-- The left module of `matAlg` is `M₂(ℚ)` (not a point).
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem matAlg_left_X : matAlg.left.X = Matrix (Fin 2) (Fin 2) ℚ := rfl

/-- The right module of `matAlg` is `M₂(ℚ)` (not a point).
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem matAlg_right_X : matAlg.right.X = mop (Matrix (Fin 2) (Fin 2) ℚ) := rfl

/-- The algebra of `matAlg` is not commutative — `E₀₁ E₁₀ ≠ E₁₀ E₀₁` in `M₂(ℚ)`.
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem mat_not_comm :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![0, 0; 1, 0] ≠
      !![0, 0; 1, 0] * !![0, 1; 0, 0] := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- Conjugation by the swap `(0 1)`, `X ↦ S X S⁻¹` with `S` the permutation matrix, as a
monoid map `M₂(ℚ) →* M₂(ℚ)` (reindexing rows and columns by the swap). -/
def swapHom : Matrix (Fin 2) (Fin 2) ℚ →* Matrix (Fin 2) (Fin 2) ℚ :=
  (Matrix.reindexRingEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).toMonoidHom

/-- Model: the automorphism of `(M₂(ℚ); M₂(ℚ), M₂(ℚ))` given by conjugation by the swap
permutation matrix on all three components — a non-identity map of `Assoc^RL`-algebras.
Catalogue: qt-def-the-colored-operad-assocrl. -/
def matAlgSwap : Alg.Hom matAlg matAlg :=
  regularAlgHom (MonTypeEquivalenceMon.inverse.map (MonCat.ofHom swapHom))

/-- `matAlgSwap` sends `E₀₀` to `E₁₁`.
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem matAlgSwap_alg_apply :
    matAlgSwap.alg.hom (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 0; 0, 1] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- `matAlgSwap` is not the identity — it moves `E₀₀`.
Catalogue: qt-def-the-colored-operad-assocrl. -/
theorem matAlgSwap_moves :
    matAlgSwap.alg.hom (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ≠ !![1, 0; 0, 0] := by
  rw [matAlgSwap_alg_apply]
  intro h
  have := congrFun (congrFun h 1) 1
  simp at this

/-- Model (Observation 3.22): `{r < a < b < l}`, the marked finite linear order on four points
with two interior points, `R = {r}`, `L = {l}` — the object `[2]` of `Δ^op ⊂ O^RL`.
Catalogue: qt-con-the-ordinary-category-o-rl-of-marked-linear-orders. -/
def intervalTwo : MarkedFinLinOrd where
  carrier := Fin 4
  R := {0}
  L := {3}
  disjoint := Set.disjoint_singleton.2 (by decide)
  isBot_of_mem_R := by rintro _ rfl b; fin_cases b <;> decide
  isTop_of_mem_L := by rintro _ rfl b; fin_cases b <;> decide

/-- `0 ↦ 0, 1 ↦ 1, 2 ↦ 1, 3 ↦ 3`, an order-preserving map `Fin 4 →o Fin 4`. -/
def collapseMap : Fin 4 →o Fin 4 :=
  ⟨![0, 1, 1, 3], by intro a b h; revert a b h; decide⟩

/-- Test (a non-identity map of `O^RL`): the endomorphism of `{r < a < b < l}` collapsing the
two interior points, `b ↦ a`, fixing `r` and `l`.
Catalogue: qt-con-the-ordinary-category-o-rl-of-marked-linear-orders. -/
def collapse : intervalTwo ⟶ intervalTwo :=
  ⟨collapseMap, by rintro _ rfl; exact rfl, by rintro _ rfl; exact rfl⟩

/-- `collapse` is not the identity — it sends the interior point `b = 2` to `a = 1`.
Catalogue: qt-con-the-ordinary-category-o-rl-of-marked-linear-orders. -/
theorem collapse_two : collapse.1 (2 : Fin 4) = (1 : Fin 4) ∧ (2 : Fin 4) ≠ 1 :=
  ⟨rfl, by decide⟩

/-- `0 ↦ 0, 1 ↦ 1, 2 ↦ 1, 3 ↦ 1`, an order-preserving map `Fin 4 →o Fin 2`. -/
def toIntervalMap : Fin 4 →o Fin 2 :=
  ⟨![0, 1, 1, 1], by intro a b h; revert a b h; decide⟩

/-- The map `{r < a < b < l} → {r < l}` of `O^RL` collapsing the interior onto `l`.
Catalogue: qt-con-the-ordinary-category-o-rl-of-marked-linear-orders. -/
def toInterval : intervalTwo ⟶ interval :=
  ⟨toIntervalMap, by rintro _ rfl; exact rfl, by rintro _ rfl; exact rfl⟩

end IntervalSanity
