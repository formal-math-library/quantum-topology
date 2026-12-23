import Canon.CategoryTheory.Triangulated.Admissible
import Canon.CategoryTheory.Triangulated.TStructure.Defs
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Functor

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A functor `T : D₁ ⥤ D₂` between categories with t-structures `t₁`, `t₂` is of *cohomological
amplitude `[a, b]`* (`-∞ ≤ a`, `b ≤ +∞`) if `T(D₁^{≥0}) ⊆ D₂^{≥a}` when `a ≠ -∞` and
`T(D₁^{≤0}) ⊆ D₂^{≤b}` when `b ≠ +∞`, i.e. `T⟦a⟧` is left t-exact and `T⟦b⟧` right t-exact; for
bounded amplitude, `H^i(T A) = 0` for `A` in the heart and `i ∉ [a, b]`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 4.2.1.
Catalogue: rt-def-cohomological-amplitude-functor. -/
structure HasCohomologicalAmplitude (T : C ⥤ D) (t₁ : Triangulated.TStructure C)
    (t₂ : Triangulated.TStructure D) (a : WithBot ℤ) (b : WithTop ℤ) : Prop where
  /-- `T(D₁^{≥0}) ⊆ D₂^{≥a}` for a finite lower bound `a`. -/
  ge (n : ℤ) (hn : a = n) (X : C) (hX : t₁.ge 0 X) : t₂.ge n (T.obj X)
  /-- `T(D₁^{≤0}) ⊆ D₂^{≤b}` for a finite upper bound `b`. -/
  le (n : ℤ) (hn : b = n) (X : C) (hX : t₁.le 0 X) : t₂.le n (T.obj X)

end Functor

namespace Triangulated.TStructure

variable {ι : Type*} {P : ι → Type*} [∀ i, Category* (P i)] [∀ i, Preadditive (P i)]
  [∀ i, HasZeroObject (P i)] [∀ i, HasShift (P i) ℤ]
  [∀ i (n : ℤ), (shiftFunctor (P i) n).Additive] [∀ i, Pretriangulated (P i)]

/-- A multifunctor `T : ∏ P_i → P` between t-categories is t-exact if it is both left t-exact
(`T(P_i^{≥0}) ⊆ P^{≥0}`) and right t-exact (`T(P_i^{≤0}) ⊆ P^{≤0}`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.3.20.
Catalogue: rt-def-t-exact-multifunctor-induced-functor-hearts. -/
structure IsTExactMulti (tP : ∀ i, TStructure (P i)) (t : TStructure C)
    (T : (∀ i, P i) ⥤ C) : Prop where
  /-- `T(P_1^{≥0}, …, P_m^{≥0}) ⊆ P^{≥0}`. -/
  isLeftTExact : IsLeftTExactMulti tP t T
  /-- `T(P_1^{≤0}, …, P_m^{≤0}) ⊆ P^{≤0}`. -/
  isRightTExact : IsRightTExactMulti tP t T

end Triangulated.TStructure

variable {ι : Type*} {P : ι → Type*} [∀ i, Category* (P i)] [∀ i, Preadditive (P i)]
  [∀ i, HasZeroObject (P i)] [∀ i, HasShift (P i) ℤ]
  [∀ i (n : ℤ), (shiftFunctor (P i) n).Additive] [∀ i, Pretriangulated (P i)]
  [CategoryTheory.IsTriangulated C] in
/-- The multifunctor `ᵖT := H^0 ∘ T ∘ (e_i) : ∏ C_i → C` induced on the hearts by a multifunctor
`T : ∏ P_i → P`, where `e_i : C_i ⊂ P_i` are the inclusions of the hearts and `H^0 = τ≥0 τ≤0`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.3.20.
Catalogue: rt-def-t-exact-multifunctor-induced-functor-hearts. -/
noncomputable def Functor.pHeartMulti (T : (∀ i, P i) ⥤ C)
    (tP : ∀ i, Triangulated.TStructure (P i)) (t : Triangulated.TStructure C) :
    (∀ i, (tP i).heart.FullSubcategory) ⥤ t.heart.FullSubcategory :=
  Functor.pi (fun i => (tP i).heart.ι) ⋙ T ⋙ t.homology 0

namespace ObjectProperty

/-- A full triangulated subcategory `C'` of a triangulated category `C` with a t-structure is
compatible with the t-structure if (1) `P(C) ∩ C'` is a Serre subcategory of the heart
`P(C)` (for every short exact sequence `X ⟶ Y ⟶ Z` of the heart, i.e. distinguished triangle with
vertices in the heart, `Y ∈ C'` iff `X, Z ∈ C'`) and (2) `C'` contains `τ≤0 S` and `τ>0 S`
(up to isomorphism) whenever it contains `S`, i.e. Mathlib's `ObjectProperty.HasInducedTStructure`.
See more: Gaitsgory, *On a vanishing conjecture appearing in the geometric Langlands
correspondence*, Definition 2.9.
Catalogue: rt-def-triangulated-subcategory-compatible-t-structure. -/
structure IsCompatibleWithTStructure (S : ObjectProperty C)
    (t : Triangulated.TStructure C) : Prop where
  /-- `C'` is a triangulated subcategory. -/
  isTriangulated : S.IsTriangulated
  /-- (1) `P(C) ∩ C'` is a Serre subcategory of the heart `P(C)`. -/
  mem_iff_of_shortExact ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : t.heart.IsAdmissibleShortExact f g) : S Y ↔ S X ∧ S Z
  /-- (2) `τ≤0 S, τ>0 S ∈ C'` (up to isomorphism) for `S ∈ C'`: `t` restricts to `C'`. -/
  hasInducedTStructure : haveI := isTriangulated; S.HasInducedTStructure t

end ObjectProperty

namespace Functor

variable {A : Type*} [Category* A]

/-- A functor `M ↦ M^♯` from `A` to itself is *`n`-periodic* if `n ≥ 1` and its `n`-th iterate
`(♯)^n` is the identity functor. An `n`-periodic `k`-linear functor is a `k`-linear functor
(`[F.Linear k]`) with this property.
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.1, unnumbered.
Catalogue: rt-def-n-periodic-k-linear-functor. -/
def IsPeriodic (F : A ⥤ A) (n : ℕ) : Prop :=
  0 < n ∧ (fun G : A ⥤ A => G ⋙ F)^[n] (𝟭 A) = 𝟭 A

end Functor

end CategoryTheory
