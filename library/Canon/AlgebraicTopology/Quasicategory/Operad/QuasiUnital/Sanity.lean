import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory

namespace FinPointed

/-- The fold `⟨2⟩ → ⟨1⟩` (binary multiplication) is a morphism of `Surj`; a `Surj` of inert maps
would miss it.
Catalogue: ht-def-surj-the-subcategory-of-pointed-finite-sets-with-surjective. -/
theorem surj_fold : ∃ g : (⟨of 2⟩ : Surj) ⟶ ⟨of 1⟩, g.hom = fold 2 :=
  ⟨⟨fold 2, fun y => by
    rcases y with _ | j
    · exact ⟨none, rfl⟩
    · exact ⟨some 0, by rw [Subsingleton.elim j 0]; rfl⟩⟩, rfl⟩

/-- `Surj` has no nullary operation: there is no morphism `⟨0⟩ → ⟨1⟩` (all of `Fin∗` has one).
Catalogue: ht-def-surj-the-subcategory-of-pointed-finite-sets-with-surjective. -/
theorem surj_not_nullary : IsEmpty ((⟨of 0⟩ : Surj) ⟶ ⟨of 1⟩) :=
  ⟨fun g => by
    obtain ⟨x, hx⟩ := g.property (some 0)
    rcases x with _ | x
    · have h := hx.symm.trans g.hom.hom.map_point
      cases h
    · exact x.elim0⟩

end FinPointed

namespace NonUnitalMon

/-- `(Bool, ∧)`, a monoid regarded as a nonunital monoid object of `Type`. -/
def boolAnd : NonUnitalMon Type where
  X := Bool
  mul := TypeCat.ofHom fun p : Bool × Bool => p.1 && p.2
  mul_assoc := by
    ext ⟨⟨a, b⟩, c⟩
    cases a <;> cases b <;> cases c <;> rfl

/-- Degenerate case: the empty semigroup `(∅, ∅ × ∅ → ∅)` is a nonunital monoid object of `Type`;
fails if `NonUnitalMon` carried a unit `1 → A` (which forces `A` nonempty).
Catalogue: ht-def-quasi-unital-algebra. -/
theorem exists_isEmpty : ∃ A : NonUnitalMon Type, IsEmpty A.X := by
  refine ⟨⟨PEmpty, TypeCat.ofHom fun p : PEmpty × PEmpty => p.1.elim, ?_⟩, ?_⟩
  · ext ⟨⟨a, _⟩, _⟩
    exact a.elim
  · exact (inferInstance : IsEmpty PEmpty)

/-- Non-instance: `Bool` with `x · y = y` has no right unit (`x · u = u ≠ x` for `x ≠ u`); fails if
`NonUnitalMon` carried a unit with the right-unit law.
Catalogue: ht-def-quasi-unital-algebra. -/
theorem exists_not_exists_isRightUnit : ∃ A : NonUnitalMon Type, ¬ ∃ u, A.IsRightUnit u := by
  refine ⟨⟨Bool, TypeCat.ofHom fun p : Bool × Bool => p.2, by ext ⟨⟨a, b⟩, c⟩; rfl⟩, ?_⟩
  rintro ⟨u, hr⟩
  have h1 := ConcreteCategory.congr_hom hr true
  have h2 := ConcreteCategory.congr_hom hr false
  exact absurd (h1.symm.trans h2) (by decide)

/-- Non-instance: implication `x · y = ¬x ∨ y` on `Bool` is not associative (`(F·F)·F = F` while
`F·(F·F) = T`), so no nonunital monoid object of `Type` has it as multiplication; fails if
`NonUnitalMon` dropped `mul_assoc`.
Catalogue: ht-def-quasi-unital-algebra. -/
theorem not_exists_imp :
    ¬ ∃ A : NonUnitalMon Type, ∃ e : A.X ≃ Bool,
      ∀ p : A.X ⊗ A.X, e (A.mul p) = (!(e p.1) || e p.2) := by
  rintro ⟨A, e, h⟩
  let f := e.symm false
  let p : (A.X ⊗ A.X) ⊗ A.X := ((f, f), f)
  have ha := congrArg e (ConcreteCategory.congr_hom A.mul_assoc p)
  have h1 : e (A.mul (f, f)) = true := by rw [h]; simp only [f, Equiv.apply_symm_apply]; rfl
  have hl : e ((A.mul ▷ A.X ≫ A.mul) p) = false := by
    change e (A.mul (A.mul (f, f), f)) = false
    rw [h]; simp only [h1, f, Equiv.apply_symm_apply]; rfl
  have hr : e (((α_ A.X A.X A.X).hom ≫ A.X ◁ A.mul ≫ A.mul) p) = true := by
    change e (A.mul (f, A.mul (f, f))) = true
    rw [h]; simp only [f, Equiv.apply_symm_apply]; rfl
  rw [hl, hr] at ha
  exact absurd ha (by decide)

/-- `Bool` with `x · y = y`, a nonunital monoid object of `Type`. -/
def boolRightZero : NonUnitalMon Type where
  X := Bool
  mul := TypeCat.ofHom fun p : Bool × Bool => p.2
  mul_assoc := by
    ext ⟨⟨a, b⟩, c⟩
    rfl

/-- A monoid object `M` of `D` with its unit forgotten. -/
def ofMonObj {D : Type*} [Category D] [MonoidalCategory D] (M : D) [MonObj M] :
    NonUnitalMon D :=
  ⟨M, MonObj.mul, MonObj.mul_assoc M⟩

/-- The unit `η : 1 → M` of a monoid object is a quasi-unit of `M` with its unit forgotten;
fails if a unit condition used the wrong unitor or side.
Catalogue: ht-def-quasi-unital-algebra. -/
theorem isQuasiUnit_one {D : Type*} [Category D] [MonoidalCategory D] (M : D) [MonObj M] :
    (ofMonObj M).IsQuasiUnit (MonObj.one : 𝟙_ D ⟶ M) := by
  refine ⟨?_, ?_⟩
  · show (λ_ M).inv ≫ MonObj.one ▷ M ≫ MonObj.mul = 𝟙 M
    rw [MonObj.one_mul, Iso.inv_hom_id]
  · show (ρ_ M).inv ≫ M ◁ MonObj.one ≫ MonObj.mul = 𝟙 M
    rw [MonObj.mul_one, Iso.inv_hom_id]

/-- `(Bool, ∧)` is quasi-unital, with quasi-unit `true`.
Catalogue: ht-def-quasi-unital-algebra. -/
theorem boolAnd_isQuasiUnital : boolAnd.IsQuasiUnital :=
  ⟨TypeCat.ofHom fun _ => true, ConcreteCategory.hom_ext _ _ fun x => by cases x <;> rfl,
    ConcreteCategory.hom_ext _ _ fun x => by cases x <;> rfl⟩

/-- Every `u : 1 → Bool` is a left unit of `x · y = y`; a definition swapping left and right units
fails.
Catalogue: ht-def-quasi-unital-algebra. -/
theorem boolRightZero_isLeftUnit (u : 𝟙_ Type ⟶ Bool) : boolRightZero.IsLeftUnit u :=
  ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Non-instance: `x · y = y` on `Bool` has no quasi-unit (a right unit `u` forces `x = u` for all
`x`), though every map is a left unit; a quasi-unit asking only for a left unit fails.
Catalogue: ht-def-quasi-unital-algebra. -/
theorem boolRightZero_not_isQuasiUnital : ¬ boolRightZero.IsQuasiUnital := by
  rintro ⟨u, -, hr⟩
  have h1 := ConcreteCategory.congr_hom hr true
  have h2 := ConcreteCategory.congr_hom hr false
  exact absurd (show true = false from h1.symm.trans h2) (by decide)

/-- The constant map `false` on `(Bool, ∧)`, multiplicative; degenerate (the zero map of
`(𝔽₂, ·)`), the negative helper of `boolAndConstFalse_not_isQuasiUnital`. -/
def boolAndConstFalse : Hom boolAnd boolAnd :=
  ⟨TypeCat.ofHom fun _ => false, by
    ext ⟨a, b⟩
    rfl⟩

/-- `(ℕ, ·)`, a monoid regarded as a nonunital monoid object of `Type`. -/
def natMul : NonUnitalMon Type where
  X := ℕ
  mul := TypeCat.ofHom fun p : ℕ × ℕ => p.1 * p.2
  mul_assoc := by
    ext ⟨⟨a, b⟩, c⟩
    exact Nat.mul_assoc a b c

/-- Squaring `n ↦ n²`, a multiplicative map `(ℕ, ·) → (ℕ, ·)` that is neither constant
nor the identity. -/
def natSq : Hom natMul natMul :=
  ⟨TypeCat.ofHom fun n : ℕ => n ^ 2, by
    ext ⟨a, b⟩
    exact Nat.mul_pow a b 2⟩

/-- Non-instance: `not` is not a morphism `(Bool, ∧) → (Bool, ∧)`; a morphism without the
multiplicativity law would accept it.
Catalogue: ht-def-quasi-unital-morphisms-and-the-category-of-quasi-unital-alge. -/
theorem not_exists_hom_not :
    ¬ ∃ f : Hom boolAnd boolAnd, f.hom = TypeCat.ofHom (fun x : Bool => !x) := by
  rintro ⟨f, hf⟩
  let p : boolAnd.X ⊗ boolAnd.X := ((true, false) : Bool × Bool)
  have h := ConcreteCategory.congr_hom f.mul_hom p
  rw [hf] at h
  exact absurd (show true = false from h) (by decide)

/-- `id_A` is quasi-unital for quasi-unital `A`, as `id_A ∘ u = u`.
Catalogue: ht-def-quasi-unital-morphisms-and-the-category-of-quasi-unital-alge. -/
theorem isQuasiUnital_id {D : Type*} [Category D] [MonoidalCategory D] (A : NonUnitalMon D)
    (hA : A.IsQuasiUnital) : Hom.IsQuasiUnital (𝟙 A) := by
  obtain ⟨u, hu⟩ := hA
  refine ⟨u, hu, ?_⟩
  show A.IsQuasiUnit (u ≫ 𝟙 A.X)
  rwa [Category.comp_id]

/-- Non-instance: `const false : (Bool, ∧) → (Bool, ∧)` is multiplicative between quasi-unital
algebras but not quasi-unital (`false` is no unit); ⸢both ends quasi-unital⸣ would accept it.
Catalogue: ht-def-quasi-unital-morphisms-and-the-category-of-quasi-unital-alge. -/
theorem boolAndConstFalse_not_isQuasiUnital : ¬ boolAndConstFalse.IsQuasiUnital := by
  rintro ⟨u, -, hl, -⟩
  have h := ConcreteCategory.congr_hom hl (true : Bool)
  exact absurd (show false = true from h) (by decide)

/-- For a commutative nonunital monoid object (`μ ∘ β = μ`) a left unit is a quasi-unit.
Catalogue: ht-def-quasi-unital-algebra. -/
theorem isQuasiUnit_of_comm {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    (A : NonUnitalMon D) (hc : (β_ A.X A.X).hom ≫ A.mul = A.mul) {u : 𝟙_ D ⟶ A.X}
    (hu : A.IsLeftUnit u) : A.IsQuasiUnit u := by
  refine ⟨hu, ?_⟩
  show (ρ_ A.X).inv ≫ A.X ◁ u ≫ A.mul = 𝟙 A.X
  rw [← hc, BraidedCategory.braiding_naturality_right_assoc, ← Category.assoc,
    rightUnitor_inv_braiding]
  exact hu

end NonUnitalMon

end CategoryTheory

namespace SSet

variable {C O : SSet.{u}} {D : Type u} [Category.{u} D] [MonoidalCategory D]

private lemma mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {s : X _⦋n⦌}
    (h : s ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R s := by
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion,
    Set.mem_image] at h
  obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := h
  exact hA s hs

private lemma mem_largestWith_one_vertex {X : SSet.{u}} {R : X _⦋1⦌ → Prop} {v : X _⦋0⦌} :
    v ∈ (Subcomplex.largestWith X 1 R).obj (op ⦋0⦌) ↔ R (X.map (SimplexCategory.σ 0).op v) := by
  refine ⟨fun h => mem_largestWith ((Subcomplex.largestWith X 1 R).map _ h), fun h => ?_⟩
  refine (le_sSup (show Subcomplex.ofSimplex v ∈
    Set.ofPred (fun A : X.Subcomplex => ∀ s ∈ A.obj (op ⦋1⦌), R s) from fun s hs => ?_) : _ ≤ _) _
    (Subcomplex.mem_ofSimplex_obj v)
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  rwa [Subsingleton.elim f (SimplexCategory.σ 0)]

private lemma mem_fullSubcomplex_zero {X : SSet.{u}} {S : X _⦋0⦌ → Prop} {x : X _⦋0⦌} :
    x ∈ (fullSubcomplex X S).obj (op ⦋0⦌) ↔ S x := by
  refine ⟨fun h => by simpa using h (𝟙 _), fun h f => ?_⟩
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  simpa using h

private lemma toHom_comp {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

private lemma isCocartesianEdge_id {X : SSet.{u}} (x : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) x :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

private lemma isCocartesianEdge_of_eq_id {X : SSet.{u}} {q : X ⟶ X} (hq : q = 𝟙 X)
    (x : X _⦋1⦌) : IsCocartesianEdge q x := by
  subst hq
  exact isCocartesianEdge_id x

/-- The vertex `A` of `N(NonUnitalMon D)`. -/
def nonUnitalMonNerveVertex (A : NonUnitalMon D) : (nerve (NonUnitalMon D)) _⦋0⦌ :=
  ComposableArrows.mk₀ A

/-- In `N(NonUnitalMon D)` with `σ = id`, the vertex `A` lies in `Alg^qu` iff `A` is quasi-unital
(its identity edge is then quasi-unital); fails for `Alg^qu = Alg^nu`.
Catalogue: ht-def-quasi-unital-morphisms-and-the-category-of-quasi-unital-alge. -/
theorem mem_quasiUnitalAlgebras_vertex_iff (A : NonUnitalMon D) :
    nonUnitalMonNerveVertex A ∈ (quasiUnitalAlgebras (𝟙 (nerve (NonUnitalMon D)))).obj (op ⦋0⦌) ↔
      A.IsQuasiUnital := by
  rw [quasiUnitalAlgebras, mem_largestWith_one_vertex]
  change NonUnitalMon.Hom.IsQuasiUnital (𝟙 A) ↔ _
  refine ⟨fun ⟨u, hu, _⟩ => ⟨u, hu⟩, fun ⟨u, hu⟩ => ⟨u, hu, ?_⟩⟩
  show A.IsQuasiUnit (u ≫ 𝟙 A.X)
  rwa [Category.comp_id]

/-- Every vertex of `CAlg^nu(C)` carries inert edges of `Comm^⊗_nu` to inert edges of `C^⊗`; fails
if the inert condition is dropped.
Catalogue: ht-def-nonunital-commutative-ring-algebra. -/
theorem nonunitalCommAlgebras_inert (q : C ⟶ finPointedNerve.{u})
    (v : (nonunitalCommAlgebras q : SSet.{u}) _⦋0⦌)
    (e : (nonunitalSuboperad (𝟙 finPointedNerve.{u} ≫ 𝟙 _) : SSet.{u}) _⦋1⦌)
    (he : IsInertOver ((nonunitalSuboperad (𝟙 finPointedNerve.{u} ≫ 𝟙 _)).ι ≫ 𝟙 _ ≫ 𝟙 _) e) :
    IsInertOver (q ≫ 𝟙 _) ((relativeFunctorSpace.toHom v.1).app _ e) :=
  mem_largestWith v.2 e he

/-- Degenerate case `C^⊗ = Comm^⊗`: every functor `Comm^⊗_nu → N(Fin∗)` over `N(Fin∗)` is a
nonunital commutative algebra (the nonunital cut of `Comm` is one).
Catalogue: ht-def-nonunital-commutative-ring-algebra. -/
theorem nonunitalCommAlgebras_self : nonunitalCommAlgebras (𝟙 finPointedNerve.{u}) = ⊤ :=
  top_le_iff.1 (le_sSup fun s _ e he => by
    have hF : (relativeFunctorSpace.toHom s).app (op ⦋1⦌) e =
        (nonunitalSuboperad (𝟙 finPointedNerve.{u} ≫ 𝟙 _)).ι.app _ e := by
      simpa using congrArg (fun φ => φ.app (op ⦋1⦌) e) (toHom_comp s)
    refine ⟨?_, isCocartesianEdge_of_eq_id (Category.comp_id _) _⟩
    rw [hF]
    exact he.1)

/-- The nonunital cut at `Comm`: the functor of a vertex of `CAlg^nu(C)` sends no edge over the
nullary `⟨0⟩ → ⟨1⟩`, as its source `Comm^⊗_nu` has only edges over surjections; fails for
`CAlg^nu = Alg_{Comm}` (all of `Comm^⊗ = N(Fin∗)`).
Catalogue: ht-def-nonunital-commutative-ring-algebra. -/
theorem nonunitalCommAlgebras_not_nullary (q : C ⟶ finPointedNerve.{u})
    (v : (nonunitalCommAlgebras q : SSet.{u}) _⦋0⦌) :
    ∀ e, q.app _ ((relativeFunctorSpace.toHom v.1).app (op ⦋1⦌) e) ≠
      finStarEdge (FinPointed.ofPartial Fin.elim0 : FinPointed.of 0 ⟶ FinPointed.of 1) := by
  intro e h
  have hq : q.app _ ((relativeFunctorSpace.toHom v.1).app _ e) = e.1 := by
    simpa using congrArg (fun φ => φ.app (op ⦋1⦌) e) (toHom_comp v.1)
  have hs := mem_largestWith e.2
  rw [← hq, h] at hs
  obtain ⟨x, hx⟩ := hs (some (0 : Fin 1))
  rcases x with _ | x
  · change none = _ at hx
    cases hx
  · exact x.elim0

/-- Every vertex of `Alg_{/O}(C)` carries inert edges to inert edges; fails if dropped.
Catalogue: ht-def-augmented-algebra-5. -/
theorem algebraObjects_inert (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u})
    (v : (algebraObjects q pO : SSet.{u}) _⦋0⦌) (e : O _⦋1⦌) (he : IsInertOver pO e) :
    IsInertOver (q ≫ pO) ((relativeFunctorSpace.toHom v.1).app _ e) :=
  mem_largestWith v.2 e he

/-- An arrow `A → A₀` of `Alg_{/O}(C)` is augmented iff its TARGET is trivial; fails if the source
is tested instead.
Catalogue: ht-def-augmented-algebra-5. -/
theorem mem_augmentedAlgebras_iff (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u})
    (f : ((ihom Δ[1]).obj (algebraObjects q pO : SSet.{u})) _⦋0⦌) :
    f ∈ (augmentedAlgebras q pO).obj (op ⦋0⦌) ↔ IsTrivialAlgebra q pO
      (relativeFunctorSpace.toHom ((algebraObjects q pO).ι.app _ ((evalArrow _ 1).app _ f))) :=
  mem_fullSubcomplex_zero

/-- Degenerate case `C^⊗ = O^⊗`: every algebra is trivial, so every arrow is augmented; fails if
⸢trivial⸣ asked for inert rather than coCartesian images.
Catalogue: ht-def-augmented-algebra-5. -/
theorem augmentedAlgebras_self (pO : O ⟶ finPointedNerve.{u}) : augmentedAlgebras (𝟙 O) pO = ⊤ :=
  top_le_iff.1 fun _ _ _ _ _ _ => isCocartesianEdge_id _

/-- The edges `0 → 1` and `0 → 0` of `Δ[1]` share their source (this and the next three
as in `…Quasicategory.CocartesianFibration.Sanity`). -/
private theorem stdSimplex_δ_one_comp_const_zero :
    SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ 𝟙 Δ[1] =
      SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
  rw [Category.comp_id, CosimplicialObject.δ]
  erw [← Functor.map_comp]
  congr 1
  ext i : 3
  fin_cases i; rfl

/-- The horn `Λ[2, 0] → Δ[1]` with edges `01 ↦ (0 → 1)` and `02 ↦ (0 → 0)`. -/
private noncomputable def hornTwoZeroOne : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  horn₂₀.isPushout.desc (𝟙 _) (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))
    stdSimplex_δ_one_comp_const_zero

/-- The horn `hornTwoZeroOne` has no filler (vertices `0, 1, 0` are not monotone). -/
private theorem not_exists_fill_hornTwoZeroOne :
    ¬ ∃ σ : Δ[2] ⟶ (Δ[1] : SSet.{u}), hornTwoZeroOne = Λ[2, 0].ι ≫ σ := by
  rintro ⟨σ, hσ⟩
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.map_surjective σ
  have h₁ := horn₂₀.isPushout.inl_desc (𝟙 _)
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero.{u}
  have h₂ := horn₂₀.isPushout.inr_desc (𝟙 _)
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero.{u}
  rw [← hornTwoZeroOne, hσ, horn.ι_ι_assoc, CosimplicialObject.δ] at h₁ h₂
  erw [← Functor.map_comp] at h₁ h₂
  rw [← SSet.stdSimplex.map_id] at h₁
  have e₁ := congrArg (fun g ↦ g.toOrderHom 1) (SSet.stdSimplex.map_injective h₁)
  have e₂ := congrArg (fun g ↦ g.toOrderHom 1) (SSet.stdSimplex.map_injective h₂)
  have hm := f.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  simp at e₁ e₂
  rw [show (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 = 1 from rfl] at e₁
  rw [show (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 from rfl] at e₂
  rw [e₁, e₂] at hm
  exact absurd hm (by decide)

/-- The diagonal edge `(0 → 1, 0 → 1)` of `Δ¹ × Δ¹` is not coCartesian for the first
projection: the horn with edges `(0 → 1, 0 → 1)` and `(0 → 1, 0 → 0)` has no filler. -/
private theorem not_isCocartesianEdge_fst_diagonal :
    ¬ IsCocartesianEdge (fst (Δ[1] : SSet.{u}) Δ[1])
      (yonedaEquiv (lift (𝟙 Δ[1]) (𝟙 Δ[1]))) := by
  intro hc
  have hw : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ lift (𝟙 Δ[1]) (𝟙 Δ[1]) =
      SSet.stdSimplex.δ 1 ≫
        lift (𝟙 Δ[1]) (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) := by
    rw [comp_lift, comp_lift, stdSimplex_δ_one_comp_const_zero]
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  have sq : CommSq (horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι (fst _ _)
      (SSet.stdSimplex.map (SimplexCategory.σ 1)) := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, lift_fst, CosimplicialObject.δ]
      erw [← Functor.map_comp]
      rw [← SSet.stdSimplex.map_id]
      congr 1
      ext i : 3
      fin_cases i <;> rfl
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, lift_fst, CosimplicialObject.δ]
      erw [← Functor.map_comp]
      rw [← SSet.stdSimplex.map_id]
      congr 1
      ext i : 3
      fin_cases i <;> rfl⟩
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 _ _
    (by rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc]) sq
  refine not_exists_fill_hornTwoZeroOne ⟨l ≫ snd _ _, ?_⟩
  rw [← Category.assoc, hl]
  apply horn₂₀.isPushout.hom_ext
  · rw [horn₂₀.isPushout.inl_desc_assoc, hornTwoZeroOne, horn₂₀.isPushout.inl_desc, lift_snd]
  · rw [horn₂₀.isPushout.inr_desc_assoc, hornTwoZeroOne, horn₂₀.isPushout.inr_desc, lift_snd]

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S` (as in
`…Algebra.Associative.Sanity`). -/
private def vertexOfHom {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

private lemma toHom_vertexOfHom {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

private lemma mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {v : X _⦋0⦌} (h : R v) :
    v ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  refine (le_sSup (show Subcomplex.ofSimplex v ∈
    Set.ofPred (fun A : X.Subcomplex => ∀ s ∈ A.obj (op ⦋0⦌), R s) from fun s hs => ?_) : _ ≤ _) _
    (Subcomplex.mem_ofSimplex_obj v)
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  rwa [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]

/-- `Δ¹ → N(Fin∗)` constant at `⟨0⟩`. -/
def zeroOverDeltaOne : (Δ[1] : SSet.{u}) ⟶ finPointedNerve.{u} := const (finStarVertex 0)

/-- Over a map factoring through `Δ⁰`, the diagonal of a coCartesian edge `e` of `Δ¹` is
coCartesian for `fst ≫ p`: lift each factor of the horn through `e` separately. -/
private lemma isCocartesianEdge_diagonal {e : (Δ[1] : SSet.{u}) _⦋1⦌}
    (he : IsCocartesianEdge zeroOverDeltaOne.{u} e) :
    IsCocartesianEdge (fst (Δ[1] : SSet.{u}) Δ[1] ≫ zeroOverDeltaOne)
      ((lift (𝟙 Δ[1]) (𝟙 Δ[1])).app _ e) := by
  intro n σ τ hσ sq
  have hσ₁ := congrArg Prod.fst hσ
  have hσ₂ := congrArg Prod.snd hσ
  have w₁ : (σ ≫ fst _ _) ≫ zeroOverDeltaOne = Λ[n + 2, 0].ι ≫ τ := by
    rw [Category.assoc, sq.w]
  have w₂ : (σ ≫ snd _ _) ≫ zeroOverDeltaOne = Λ[n + 2, 0].ι ≫ τ := by
    rw [← w₁, zeroOverDeltaOne, comp_const, comp_const]
  obtain ⟨⟨l₁, hl₁, hr₁⟩⟩ := he n (σ ≫ fst _ _) τ hσ₁ ⟨w₁⟩
  obtain ⟨⟨l₂, hl₂, -⟩⟩ := he n (σ ≫ snd _ _) τ hσ₂ ⟨w₂⟩
  exact ⟨⟨{ l := lift l₁ l₂
            fac_left := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, lift_fst, hl₁]
              · rw [Category.assoc, lift_snd, hl₂]
            fac_right := by rw [lift_fst_assoc, hr₁] }⟩⟩

/-- The diagonal `Δ¹ → Δ¹ × Δ¹`, a section of `fst`, as a vertex of `Alg_{/Δ¹}(Δ¹ × Δ¹)`
over `zeroOverDeltaOne`. -/
def diagonalAlgebra :
    (algebraObjects (fst (Δ[1] : SSet.{u}) Δ[1]) zeroOverDeltaOne : SSet.{u}) _⦋0⦌ :=
  ⟨vertexOfHom (lift (𝟙 Δ[1]) (𝟙 Δ[1])) (lift_fst _ _), mem_largestWith_zero fun e he => by
    rw [toHom_vertexOfHom]
    refine ⟨?_, isCocartesianEdge_diagonal he.2⟩
    rw [← NatTrans.comp_app_apply, lift_fst_assoc, Category.id_comp]
    exact he.1⟩

/-- Catalogue: ht-def-augmented-algebra-5. -/
theorem not_isTrivialAlgebra_diagonalAlgebra :
    ¬ IsTrivialAlgebra (fst (Δ[1] : SSet.{u}) Δ[1]) zeroOverDeltaOne
      (relativeFunctorSpace.toHom diagonalAlgebra.1) := by
  intro h
  have hc := h (yonedaEquiv (𝟙 Δ[1])) (by rw [zeroOverDeltaOne, const_app]; rfl)
  rw [diagonalAlgebra, toHom_vertexOfHom, ← yonedaEquiv_comp, Category.id_comp] at hc
  exact not_isCocartesianEdge_fst_diagonal hc

/-- Non-instance: an arrow of `Alg_{/Δ¹}(Δ¹ × Δ¹)` into the non-trivial `diagonalAlgebra` (e.g. its
identity) is not augmented; fails for `Alg^aug = Fun(Δ¹, Alg)`.
Catalogue: ht-def-augmented-algebra-5. -/
theorem exists_not_mem_augmentedAlgebras :
    ∃ f : ((ihom Δ[1]).obj (algebraObjects (fst (Δ[1] : SSet.{u}) Δ[1]) zeroOverDeltaOne :
        SSet.{u})) _⦋0⦌, (evalArrow _ 1).app _ f = diagonalAlgebra ∧
      f ∉ (augmentedAlgebras (fst (Δ[1] : SSet.{u}) Δ[1]) zeroOverDeltaOne).obj (op ⦋0⦌) := by
  have hw : ∀ {Y : SSet.{u}} (c : Δ[0] ⟶ Y), lift (const (stdSimplex.obj₀Equiv.symm 1)) c =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ ((Δ[1] : SSet.{u}) ◁ c) := fun c => by
    rw [lift_whiskerLeft, Category.id_comp]
  have hev : (evalArrow _ 1).app _
      (yonedaEquiv (curry (snd Δ[1] Δ[0] ≫ yonedaEquiv.symm diagonalAlgebra))) =
      diagonalAlgebra := by
    rw [← yonedaEquiv_comp, evalArrow, ← Category.assoc, comp_lift, Category.comp_id, comp_const,
      hw, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app, lift_snd_assoc,
      Category.id_comp,
      Equiv.apply_symm_apply]
  refine ⟨_, hev, fun hf => ?_⟩
  rw [mem_augmentedAlgebras_iff, hev] at hf
  exact not_isTrivialAlgebra_diagonalAlgebra hf

end SSet
