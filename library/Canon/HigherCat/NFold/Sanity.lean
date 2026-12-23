import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.BarTwoSlice
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.IndiscreteMonoidNerve
import Canon.Lemmas.HigherCat.Intertwiner
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.PotentialNerve
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete

/-!
# Tests of n-uple, n-fold and complete n-fold Segal spaces

The conditions of `Canon.HigherCat.NFold` are tested on four families of diagrams: constant
diagrams, diagrams without any direction, simplicial spaces regarded as diagrams with one
direction, and the two ways of regarding a simplicial space as a diagram with two directions,
constant in the second or in the first of them. The last family separates the n-fold condition
from the n-uple one. The double nerves of some 2-categories, among them the objects of `Θ₂`, are
complete 2-fold Segal spaces that are constant in neither direction. The iterative form of the
three conditions, in which an (n+1)-uple simplicial space is a simplicial object in n-uple
simplicial spaces, follows, and a diagram with three directions shows that globularity is asked
above every earlier index.

The diagrams are written out in terms of Mathlib: a constant diagram is a value of
`Functor.const`, a set is regarded as a discrete space by `SimplicialObject.const`, and a
simplicial space is placed in a direction by composing with an evaluation functor `Pi.eval`.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### The diagrams of the tests -/

/-- A simplicial set `Y` regarded as a simplicial space with discrete levels: its level `m` is
the set of `m`-simplices of `Y`, regarded as a constant simplicial set. -/
def discreteLevels (Y : SSet.{u}) : SimplicialObject SSet.{u} :=
  Y ⋙ SimplicialObject.const (Type u)

/-- A simplicial space `X` regarded as a 1-uple simplicial space `k ↦ X_k`. -/
def oneDirection (X : SimplicialObject SSet.{u}) : NUpleSimplicialSpace.{u} 1 :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ X

/-- The 2-uple simplicial space `(k, l) ↦ X_k` of a simplicial space `X`: it is `X` in the first
direction and constant in the second. -/
def firstDirection (X : SimplicialObject SSet.{u}) : NUpleSimplicialSpace.{u} 2 :=
  (Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙ X

/-- The 2-uple simplicial space `(k, l) ↦ X_l` of a simplicial space `X`: it is constant in the
first direction and `X` in the second. -/
def secondDirection (X : SimplicialObject SSet.{u}) : NUpleSimplicialSpace.{u} 2 :=
  (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ X

/-! ### Constant diagrams -/

/-- A constant n-uple simplicial space on a Kan complex is an n-uple Segal space. -/
theorem isNUpleSegal_const (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K] :
    IsNUpleSegal ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj K) :=
  fun _ _ => isSegalSpace_const K

/-- With at least one direction, the constant n-uple simplicial space on a simplicial set `K`
is an n-uple Segal space exactly when `K` is a Kan complex: the levels of an n-uple Segal space
are spaces. -/
theorem isNUpleSegal_const_succ_iff (n : ℕ) (K : SSet.{u}) :
    IsNUpleSegal ((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj K) ↔
      SSet.KanComplex K :=
  ⟨fun h => (h 0 (zeroIndex (n + 1))).1 0, fun _ => isNUpleSegal_const (n + 1) K⟩

/-- A constant n-uple simplicial space is essentially constant. -/
theorem isEssentiallyConstant_const (n : ℕ) (K : SSet.{u}) :
    IsEssentiallyConstant ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj K) :=
  fun _ => isWeakEquivalence_id K

/-- An n-uple simplicial space is essentially constant exactly when it receives a levelwise weak
homotopy equivalence from a constant diagram. -/
theorem isEssentiallyConstant_iff_exists_const {n : ℕ} (X : NUpleSimplicialSpace.{u} n) :
    IsEssentiallyConstant X ↔
      ∃ (K : SSet.{u}) (φ : (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj K ⟶ X),
        ∀ k, IsWeakEquivalence (φ.app k) := by
  constructor
  · intro h
    refine ⟨X.obj (op (zeroIndex n)),
      { app := fun k => X.map (toZero k.unop).op, naturality := ?_ }, fun k => h k.unop⟩
    intro k l f
    have e : (toZero k.unop).op ≫ f = (toZero l.unop).op :=
      Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
    rw [← X.map_comp, e]
  · rintro ⟨K, φ, hφ⟩ k
    have nat := φ.naturality (toZero k).op
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at nat
    exact IsWeakEquivalence.of_comp_left (hφ (op (zeroIndex n))) (nat ▸ hφ (op k))

/-- A constant n-uple simplicial space on a Kan complex is an n-fold Segal space. -/
theorem isNFoldSegal_const_diagram (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K] :
    IsNFoldSegal ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj K) :=
  ⟨isNUpleSegal_const n K, fun _ _ _ => isWeakEquivalence_id K⟩

/-- The constant n-uple simplicial space on `K` is a complete n-fold Segal space exactly when
`K` is a Kan complex: a space is an `(∞, n)`-category all of whose morphisms are invertible. -/
theorem isCompleteNFoldSegal_const_iff (n : ℕ) (K : SSet.{u}) :
    IsCompleteNFoldSegal ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj K) ↔
      SSet.KanComplex K :=
  ⟨fun h => h.2.1 (zeroIndex n), fun h => ⟨haveI := h; isNFoldSegal_const_diagram n K, fun _ => h,
    fun _ _ => (isCompleteSegalSpace_const_iff K).2 h⟩⟩

/-- The constant n-uple simplicial space on a set, regarded as a discrete space, is a complete
n-fold Segal space. -/
theorem isCompleteNFoldSegal_const_discrete (n : ℕ) (S : Type u) :
    IsCompleteNFoldSegal ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      ((SimplicialObject.const (Type u)).obj S)) :=
  (isCompleteNFoldSegal_const_iff n _).2 (inferInstanceAs (SSet.KanComplex (discrete.obj S)))

/-- The constant n-uple simplicial space on the simplicial interval is not a complete n-fold
Segal space, because the interval is not a Kan complex. -/
theorem not_isCompleteNFoldSegal_const_interval (n : ℕ) :
    ¬ IsCompleteNFoldSegal ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[1] : SSet.{u})) :=
  fun h => not_kanComplex_stdSimplex_one ((isCompleteNFoldSegal_const_iff n _).1 h)

/-! ### No directions, and the levels -/

/-- Without any direction every diagram, a single simplicial set, is a 0-fold Segal space. -/
theorem isNFoldSegal_zero (X : NUpleSimplicialSpace.{u} 0) : IsNFoldSegal X :=
  ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- Without any direction the n-uple Segal condition is empty: it holds for every diagram, also
for a single simplicial set that is not a Kan complex. -/
theorem isNUpleSegal_zero (X : NUpleSimplicialSpace.{u} 0) : IsNUpleSegal X :=
  fun i => i.elim0

/-- With at least one direction every level of an n-uple Segal space is a Kan complex: it is a
level of the Segal space obtained by letting the last index vary. -/
theorem IsNUpleSegal.kanComplex {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsNUpleSegal X) (k : Fin (n + 1) → SimplexCategory) :
    SSet.KanComplex (X.obj (op k)) := by
  have hK := (h (Fin.last n) k).1 (k (Fin.last n)).len
  have e : (sliceFunctor (Fin.last n) k).obj ⦋(k (Fin.last n)).len⦌ = k := by
    funext j
    by_cases hj : j = Fin.last n
    · subst hj
      simp [sliceFunctor, Functor.pi']
    · simp [sliceFunctor, Functor.pi', hj]
  exact e ▸ hK

/-- Without any direction a diagram is a complete 0-fold Segal space exactly when its only
level is a Kan complex. -/
theorem isCompleteNFoldSegal_zero_iff (X : NUpleSimplicialSpace.{u} 0) :
    IsCompleteNFoldSegal X ↔ SSet.KanComplex (X.obj (op fun _ => ⦋0⦌)) := by
  refine ⟨fun h => h.2.1 _, fun h => ⟨isNFoldSegal_zero X, fun k => ?_, fun i => i.elim0⟩⟩
  obtain rfl : k = zeroIndex 0 := funext fun i => i.elim0
  exact h

/-- With at least one direction, the levels of an n-fold Segal space that satisfies the
completeness condition in every direction are Kan complexes: the clause on the levels only
matters when there is no direction. -/
theorem isCompleteNFoldSegal_succ_iff {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsCompleteNFoldSegal X ↔ IsNFoldSegal X ∧ ∀ i, SatisfiesCSS X i := by
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun k => ?_, h.2⟩⟩
  have hK := (h.2 (Fin.last n) k).1.1 (k (Fin.last n)).len
  have e : (sliceFunctor (Fin.last n) (zeroAfter (Fin.last n) k)).obj
      ⦋(k (Fin.last n)).len⦌ = k := by
    funext j
    by_cases hj : j = Fin.last n
    · subst hj
      simp [sliceFunctor, Functor.pi']
    · simp [sliceFunctor, Functor.pi', zeroAfter, hj, (Fin.le_last j).not_gt]
  exact e ▸ hK

/-! ### One direction -/

section OneDirection

variable (X : SimplicialObject SSet.{u})

/-- A simplicial space, regarded as a 1-uple simplicial space, is a 1-uple Segal space exactly
when it is a Segal space. -/
theorem isNUpleSegal_oneDirection_iff : IsNUpleSegal (oneDirection X) ↔ IsSegalSpace X := by
  change IsNUpleSegal (ofSimplicial.obj X) ↔ _
  constructor
  · intro h
    have h0 := h 0 (zeroIndex 1)
    rwa [ofSimplicial_slice] at h0
  · intro h i k
    rwa [ofSimplicial_slice]

/-- A simplicial space, regarded as a 1-uple simplicial space, is a 1-fold Segal space exactly
when it is a Segal space: with one direction the globularity condition is empty. -/
theorem isNFoldSegal_oneDirection_iff : IsNFoldSegal (oneDirection X) ↔ IsSegalSpace X := by
  rw [IsNFoldSegal, isNUpleSegal_oneDirection_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun i k l => ?_⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change IsWeakEquivalence
    (((freezeFunctor (0 : Fin 1) k).op ⋙ ofSimplicial.obj X).map (toZero l).op)
  rw [ofSimplicial_freeze_map]
  exact isWeakEquivalence_id _

/-- A simplicial space, regarded as a 1-uple simplicial space, is a complete 1-fold Segal space
exactly when it is a complete Segal space. -/
theorem isCompleteNFoldSegal_oneDirection_iff :
    IsCompleteNFoldSegal (oneDirection X) ↔ IsCompleteSegalSpace X := by
  rw [IsCompleteNFoldSegal, isNFoldSegal_oneDirection_iff]
  change _ ∧ _ ∧ (∀ (i : Fin 1) (k : Fin 1 → SimplexCategory),
    IsCompleteSegalSpace ((ofSimplicial.obj X).slice i k)) ↔ _
  constructor
  · rintro ⟨-, -, h⟩
    have h0 := h 0 (zeroIndex 1)
    rwa [ofSimplicial_slice] at h0
  · intro h
    refine ⟨h.1, fun k => h.1.1 (k 0).len, fun i k => ?_⟩
    rwa [ofSimplicial_slice]

/-- A simplicial space, regarded as a 1-uple simplicial space, is essentially constant exactly
when all its degeneracy maps from the level `0` are weak homotopy equivalences. -/
theorem isEssentiallyConstant_oneDirection_iff :
    IsEssentiallyConstant (oneDirection X) ↔
      ∀ m : ℕ, IsWeakEquivalence (X.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op) :=
  ⟨fun h m => h fun _ => ⦋m⦌, fun h k => h (k 0).len⟩

end OneDirection

/-- The nerve of a category, with discrete levels, is a 1-fold Segal space. -/
theorem isNFoldSegal_nerve (C : Type u) [Category.{u} C] :
    IsNFoldSegal (oneDirection (discreteLevels (nerve C))) :=
  (isNFoldSegal_oneDirection_iff _).2 (isSegalSpace_comp_discrete_of_isStrictSegal (nerve C))

/-- The inner horn `Λ[2, 1]`, two composable arrows without a composite, with discrete levels,
is not a 1-uple Segal space. -/
theorem not_isNUpleSegal_horn :
    ¬ IsNUpleSegal (oneDirection (discreteLevels (Λ[2, 1] : SSet.{u}))) :=
  fun h => not_isStrictSegal_horn_two_one
    ((isSegalSpace_comp_discrete_iff_isStrictSegal _).1 ((isNUpleSegal_oneDirection_iff _).1 h))

/-- The nerve of the ordered set `Fin 2`, a 1-fold Segal space, is not essentially constant: it
has an arrow that is not an identity. -/
theorem not_isEssentiallyConstant_nerve_fin_two :
    ¬ IsEssentiallyConstant (oneDirection (discreteLevels (nerve (Fin 2)))) := by
  intro h
  have h1 := (isEssentiallyConstant_oneDirection_iff _).1 h 1
  exact not_surjective_nerve_fin_two_degeneracy
    ((isWeakEquivalence_discrete_map_iff _).1 h1).2

/-- An essentially constant diagram need not be constant. Take the simplicial space whose level
`k` is the nerve of the codiscrete category on the set of `k`-simplices of the nerve of the
category with two objects and exactly one arrow between any two of them, regarded as a 1-uple
simplicial space. Its levels are contractible, so that its degeneracy maps are weak homotopy
equivalences and it is essentially constant; but the degeneracy map from level `0` to level `1`
is not an isomorphism, because the arrow between the two different objects is no identity
arrow. -/
theorem isEssentiallyConstant_oneDirection_codiscrete_and_not_isIso :
    IsEssentiallyConstant
        (oneDirection (nerve (Codiscrete Bool) ⋙ Codiscrete.functorToCat ⋙ nerveFunctor)) ∧
      ¬ IsIso ((oneDirection (nerve (Codiscrete Bool) ⋙ Codiscrete.functorToCat ⋙
        nerveFunctor)).map (toZero fun _ : Fin 1 => ⦋1⦌).op) := by
  have : Nonempty ((nerve (Codiscrete Bool)).obj (op ⦋0⦌)) :=
    ⟨nerveEquiv.symm (Codiscrete.mk true)⟩
  refine ⟨(isEssentiallyConstant_oneDirection_iff _).2 fun m =>
    isWeakEquivalence_nerveMap_functorOfFun _, fun hiso => ?_⟩
  have hiso' : IsIso ((nerve (Codiscrete Bool) ⋙ Codiscrete.functorToCat ⋙ nerveFunctor).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) := hiso
  have happ : IsIso (((nerve (Codiscrete Bool) ⋙ Codiscrete.functorToCat ⋙ nerveFunctor).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)) :=
    NatIso.isIso_app_of_isIso _ (op ⦋0⦌)
  obtain ⟨e, he0, he1⟩ : ∃ e : (nerve (Codiscrete Bool)) _⦋1⦌,
      (e.obj 0).as = false ∧ (e.obj 1).as = true :=
    ⟨ComposableArrows.mk₁ (X₀ := Codiscrete.mk false) (X₁ := Codiscrete.mk true) ⟨⟩, rfl, rfl⟩
  obtain ⟨x, hx⟩ := ((isIso_iff_bijective _).1 happ).2 (nerveEquiv.symm (Codiscrete.mk e))
  have h₁ := congrArg (nerveCodiscreteVertexIso ((nerve (Codiscrete Bool)) _⦋1⦌)).hom hx
  have h₂ := congrArg (fun φ : (nerve (Codiscrete ((nerve (Codiscrete Bool)) _⦋0⦌))) _⦋0⦌ ⟶
      (nerve (Codiscrete Bool)) _⦋1⦌ => φ x)
    (nerveMap_functorOfFun_app_comp_nerveCodiscreteVertexIso_hom
      ((nerve (Codiscrete Bool)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op))
  have h₃ : (nerve (Codiscrete Bool)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      ((nerveCodiscreteVertexIso ((nerve (Codiscrete Bool)) _⦋0⦌)).hom x) = e :=
    h₂.symm.trans h₁
  have h0 := congrArg (fun s : (nerve (Codiscrete Bool)) _⦋1⦌ => (s.obj 0).as) h₃
  have h1 := congrArg (fun s : (nerve (Codiscrete Bool)) _⦋1⦌ => (s.obj 1).as) h₃
  exact absurd ((he0.symm.trans (h0.symm.trans h1)).trans he1) (by decide)

/-- The nerve of a partially ordered set, with discrete levels, is a complete 1-fold Segal
space: its only isomorphisms are identities. -/
theorem isCompleteNFoldSegal_nerve_of_partialOrder (P : Type u) [PartialOrder P] :
    IsCompleteNFoldSegal (oneDirection (discreteLevels (nerve P))) :=
  (isCompleteNFoldSegal_oneDirection_iff _).2
    (isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder P)

/-- The nerve of the category with two objects and exactly one arrow between any two of them
is a 1-fold Segal space with Kan levels that is not complete: its two objects are isomorphic
and different. -/
theorem not_isCompleteNFoldSegal_nerve_codiscrete_bool :
    ¬ IsCompleteNFoldSegal (oneDirection (discreteLevels (nerve (Codiscrete Bool)))) :=
  fun h => not_isCompleteSegalSpace_nerve_comp_discrete_codiscrete_bool
    ((isCompleteNFoldSegal_oneDirection_iff _).1 h)

/-! ### Two directions -/

section TwoDirections

variable (X : SimplicialObject SSet.{u})

/-- The 2-uple space `(k, l) ↦ X_l` is a 2-uple Segal space exactly when `X` is a Segal
space. -/
theorem isNUpleSegal_secondDirection_iff :
    IsNUpleSegal (secondDirection X) ↔ IsSegalSpace X := by
  constructor
  · intro h
    exact h 1 (zeroIndex 2)
  · intro h i k
    fin_cases i
    · have := h.1 (k 1).len
      exact (vertical_slice_zero X k).symm ▸ isSegalSpace_const _
    · exact h

/-- The 2-uple space `(k, l) ↦ X_l` is a 2-fold Segal space exactly when `X` is a Segal space
all of whose degeneracy maps from the level `0` are weak homotopy equivalences: globularity
asks that the second direction be essentially constant where the first index is `0`, which
here is everywhere. -/
theorem isNFoldSegal_secondDirection_iff :
    IsNFoldSegal (secondDirection X) ↔
      IsSegalSpace X ∧ ∀ m : ℕ, IsWeakEquivalence (X.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op) := by
  rw [IsNFoldSegal, isNUpleSegal_secondDirection_iff]
  refine and_congr_right fun _ => ⟨fun h m => h 0 (zeroIndex 2) fun _ => ⦋m⦌, fun h i k l => ?_⟩
  fin_cases i
  · exact h (l 1).len
  · exact isWeakEquivalence_of_eq_id _ rfl (X.map_id _)

/-- The 2-uple space `(k, l) ↦ X_l` is essentially constant exactly when all degeneracy maps
of `X` from the level `0` are weak homotopy equivalences: both directions count. -/
theorem isEssentiallyConstant_secondDirection_iff :
    IsEssentiallyConstant (secondDirection X) ↔
      ∀ m : ℕ, IsWeakEquivalence (X.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op) :=
  ⟨fun h m => h fun _ => ⦋m⦌, fun h k => h (k 1).len⟩

/-- The 2-uple space `(k, l) ↦ N(C)_l` built from the nerve of a category is a 2-uple Segal
space. -/
theorem isNUpleSegal_secondDirection_nerve (C : Type u) [Category.{u} C] :
    IsNUpleSegal (secondDirection (discreteLevels (nerve C))) :=
  (isNUpleSegal_secondDirection_iff _).2 (isSegalSpace_comp_discrete_of_isStrictSegal (nerve C))

/-- The 2-uple space `(k, l) ↦ N(Fin 2)_l` is a 2-uple Segal space that is not a 2-fold Segal
space: where the first index is `0` it still depends on the second. -/
theorem not_isNFoldSegal_secondDirection_nerve_fin_two :
    ¬ IsNFoldSegal (secondDirection (discreteLevels (nerve (Fin 2)))) := by
  intro h
  have h1 := ((isNFoldSegal_secondDirection_iff _).1 h).2 1
  exact not_surjective_nerve_fin_two_degeneracy
    ((isWeakEquivalence_discrete_map_iff _).1 h1).2

/-- The 2-uple space `(k, l) ↦ N(Fin 2)_l` is not essentially constant: it is constant in the
first direction only, and in the second the degeneracy map from objects to arrows is not a weak
homotopy equivalence. -/
theorem not_isEssentiallyConstant_secondDirection_nerve_fin_two :
    ¬ IsEssentiallyConstant (secondDirection (discreteLevels (nerve (Fin 2)))) := by
  intro h
  have h1 := (isEssentiallyConstant_secondDirection_iff _).1 h 1
  exact not_surjective_nerve_fin_two_degeneracy
    ((isWeakEquivalence_discrete_map_iff _).1 h1).2

/-- The 2-uple space `(k, l) ↦ X_k`, which extends a simplicial space `X` by a constant second
direction, is a 2-fold Segal space exactly when `X` is a Segal space: this is how a Segal space
is regarded as a 2-fold one. -/
theorem isNFoldSegal_firstDirection_iff :
    IsNFoldSegal (firstDirection X) ↔ IsSegalSpace X := by
  change IsNFoldSegal (ofSimplicial.obj X).extension ↔ _
  constructor
  · intro h
    exact h.1 0 (zeroIndex 2)
  · intro h
    refine ⟨fun i k => ?_, fun i k l => ?_⟩
    · fin_cases i
      · exact h
      · have := h.1 (k 0).len
        exact (extension_slice_one X k).symm ▸ isSegalSpace_const _
    · fin_cases i <;> exact isWeakEquivalence_of_eq_id _ rfl (X.map_id _)

/-- The 2-uple space `(k, l) ↦ X_k` is a 2-uple Segal space exactly when `X` is a Segal space:
in the first direction it is `X`, in the second it is constant on a level of `X`. -/
theorem isNUpleSegal_firstDirection_iff :
    IsNUpleSegal (firstDirection X) ↔ IsSegalSpace X := by
  refine ⟨fun h => ?_, fun h => ((isNFoldSegal_firstDirection_iff X).2 h).1⟩
  change IsNUpleSegal (ofSimplicial.obj X).extension at h
  exact h 0 (zeroIndex 2)

/-- The 2-uple space `(k, l) ↦ (Λ[2, 1])_k` built from the inner horn, constant in the second
direction, is not a 2-uple Segal space: the Segal condition fails in the first direction. -/
theorem not_isNUpleSegal_firstDirection_horn :
    ¬ IsNUpleSegal (firstDirection (discreteLevels (Λ[2, 1] : SSet.{u}))) :=
  fun h => not_isStrictSegal_horn_two_one
    ((isSegalSpace_comp_discrete_iff_isStrictSegal _).1
      ((isNUpleSegal_firstDirection_iff _).1 h))

/-- The 2-uple space `(k, l) ↦ X_k` is a complete 2-fold Segal space exactly when `X` is a
complete Segal space. -/
theorem isCompleteNFoldSegal_firstDirection_iff :
    IsCompleteNFoldSegal (firstDirection X) ↔ IsCompleteSegalSpace X := by
  constructor
  · intro h
    exact h.2.2 0 (zeroIndex 2)
  · intro h
    refine ⟨(isNFoldSegal_firstDirection_iff X).2 h.1, fun k => h.1.1 (k 0).len, fun i k => ?_⟩
    fin_cases i
    · exact h
    · exact (extension_slice_one X _).symm ▸ (isCompleteSegalSpace_const_iff _).2 (h.1.1 _)

end TwoDirections

/-- The morphism of multi-indices from `(1, 1)` to `(1, 0)` that is the identity in the first
place: it inserts an identity 2-morphism on a 1-morphism. -/
def oneOneToOneZero : (fun _ : Fin 2 => ⦋1⦌) ⟶ (fun i : Fin 2 => if i = 0 then ⦋1⦌ else ⦋0⦌) :=
  fun i => if h : i = 0 then eqToHom (by simp [h]) else SimplexCategory.const _ _ 0

/-- A complete 2-fold Segal space that depends on both of its indices: the double nerve of the
2-category of the unit and the object `Z`. It has a 1-morphism that is not an identity, so the
degeneracy from the objects to the level `(1, 0)` is no weak equivalence, and a 2-morphism
between two different 1-morphisms, so neither is the degeneracy from the level `(1, 0)` to the
level `(1, 1)`. -/
theorem isCompleteNFoldSegal_zeroSquareSpace_and_not_isWeakEquivalence :
    IsCompleteNFoldSegal (zeroSquareSpace 1) ∧
      ¬ IsWeakEquivalence ((zeroSquareSpace 1).map
        (toZero fun i : Fin 2 => if i = 0 then ⦋1⦌ else ⦋0⦌).op) ∧
      ¬ IsWeakEquivalence ((zeroSquareSpace 1).map oneOneToOneZero.op) := by
  refine ⟨isCompleteNFoldSegal_zeroSquareSpace 1, fun h => ?_, fun h => ?_⟩
  · let s : ZeroLineSquare 1 0 :=
      ZeroLineSquare.ofChain 0 (ZeroLineChain.alternating 1 true true false)
    obtain ⟨x, hx⟩ := ((isWeakEquivalence_discrete_map_iff _).1 h).2 (MonoidChain.ofList [s] 1)
    have h00 := congrArg
      (fun z : MonoidChain (ZeroLineSquare 1 0) 1 => (z.1 0 1).val 0 0 0 0) hx
    have h01 := congrArg
      (fun z : MonoidChain (ZeroLineSquare 1 0) 1 => (z.1 0 1).val 0 1 0 0) hx
    exact absurd (h00.symm.trans h01) (by decide)
  · let s : ZeroLineSquare 1 1 := ZeroLineSquare.ofChains
      (fun u => ZeroLineChain.alternating 1 true true (u == 0)) (by decide)
    obtain ⟨x, hx⟩ := ((isWeakEquivalence_discrete_map_iff _).1 h).2 (MonoidChain.ofList [s] 1)
    have h00 := congrArg
      (fun z : MonoidChain (ZeroLineSquare 1 1) 1 => (z.1 0 1).val 0 1 0 0) hx
    have h01 := congrArg
      (fun z : MonoidChain (ZeroLineSquare 1 1) 1 => (z.1 0 1).val 0 1 0 1) hx
    exact absurd (h00.symm.trans h01) (by decide)

/-- The objects of Joyal's category `Θ₂` are complete 2-fold Segal spaces. The object
`[m]([k_1], …, [k_m])` is the 2-category with objects `0, …, m` that is freely generated, for each
`l`, by a chain of `k_l` composable 2-morphisms between arrows from `l - 1` to `l`. The level
`(a, b)` of its double nerve consists of the monotone maps `c` from `⦋a⦌` to `⦋m⦌` together with a
monotone map from `⦋b⦌` to `⦋k_l⦌` for each `l` with `c 0 < l ≤ c a`. -/
theorem isCompleteNFoldSegal_thetaTwo {m : ℕ} (k : Fin m → ℕ) :
    IsCompleteNFoldSegal (intertwiner (fun l => nerve (Fin (k l + 1))) ⋙ discrete) :=
  isCompleteNFoldSegal_intertwiner fun l =>
    isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder (Fin (k l + 1))

/-- The object `[1]([1])` of `Θ₂`, a free 2-morphism between two parallel arrows, depends on both
of its indices: its arrows are not all identities, and neither are its 2-morphisms. -/
theorem not_isWeakEquivalence_thetaTwo_one_one :
    ¬ IsWeakEquivalence ((intertwiner (fun _ : Fin 1 => nerve (Fin 2)) ⋙ discrete).map
        (toZero fun i : Fin 2 => if i = 0 then ⦋1⦌ else ⦋0⦌).op) ∧
      ¬ IsWeakEquivalence ((intertwiner (fun _ : Fin 1 => nerve (Fin 2)) ⋙ discrete).map
        oneOneToOneZero.op) := by
  let e : ComposableArrows (Fin 2) 1 := ComposableArrows.mk₁ (homOfLE (Fin.zero_le 1))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := ((isWeakEquivalence_discrete_map_iff _).1 h).2
      ⟨e, fun _ _ => ComposableArrows.mk₀ 0⟩
    have h₀ := congrArg (fun p => p.1.obj 0) hx
    have h₁ := congrArg (fun p => p.1.obj 1) hx
    exact absurd (h₀.symm.trans h₁) (by decide)
  · obtain ⟨x, hx⟩ := ((isWeakEquivalence_discrete_map_iff _).1 h).2 ⟨e, fun _ _ => e⟩
    have h' := IntertwinerElement.congr_snd hx 0 ⟨le_rfl, le_rfl⟩
    have h₀ := congrArg (fun p : ComposableArrows (Fin 2) 1 => p.obj 0) h'
    have h₁ := congrArg (fun p : ComposableArrows (Fin 2) 1 => p.obj 1) h'
    exact absurd (h₀.symm.trans h₁) (by decide)

/-- The double nerve of the natural numbers under addition with their order, which is the
2-category with one object, the natural numbers as 1-morphisms and a 2-morphism from `a` to `b`
when `a ≤ b`, is a complete 2-fold Segal space: no 1-morphism but the identity is invertible,
and no 2-morphism but an identity. -/
theorem isCompleteNFoldSegal_monoidNerveSet_nat :
    IsCompleteNFoldSegal (monoidNerveSet (Multiplicative ℕ) ⋙ discrete) :=
  isCompleteNFoldSegal_monoidNerveSet_comp_discrete _ (fun _ _ h h' => le_antisymm h h')
    fun _ h => isUnit_iff_eq_one.1 h

/-- Completeness in the second direction is asked above every 1-morphism, not above the object
alone. The double nerve of the natural numbers with any two comparable is a 2-fold Segal space
with Kan levels that is complete in the first direction and whose slice in the second direction
is complete where the first index is `0`, and it is not a complete 2-fold Segal space: two
different 1-morphisms are joined by an invertible 2-morphism. -/
theorem not_isCompleteNFoldSegal_indiscreteNatNerve :
    IsNFoldSegal indiscreteNatNerve ∧
      (∀ k, SSet.KanComplex (indiscreteNatNerve.obj (op k))) ∧
      SatisfiesCSS indiscreteNatNerve 0 ∧
      IsCompleteSegalSpace (indiscreteNatNerve.slice 1 (zeroIndex 2)) ∧
      ¬ IsCompleteNFoldSegal indiscreteNatNerve :=
  ⟨isNFoldSegal_indiscreteNatNerve, kanComplex_indiscreteNatNerve,
    satisfiesCSS_zero_indiscreteNatNerve,
    (isCompleteSegalSpace_orderSpace_iff (MonoidChain IndiscreteNat 0)).2
      fun _ _ _ _ => MonoidChain.eq_of_eq_zero rfl _ _,
    fun h => not_satisfiesCSS_one_indiscreteNatNerve (h.2.2 1)⟩

/-- Completeness is asked in each direction with the later indices `0` and the earlier ones
arbitrary. The double nerve of the 2-category with one object, the natural numbers as
1-morphisms and one 2-morphism between any two, is a 2-fold Segal space, complete in the first
direction; in the second it is complete over the index `0` but not over the index `1`, so it is
no complete 2-fold Segal space. -/
theorem isNFoldSegal_potentialNerve_and_not_isCompleteNFoldSegal :
    IsNFoldSegal potentialNerve ∧
      (∀ k, IsCompleteSegalSpace (potentialNerve.slice 0 k)) ∧
      (∀ k : Fin 2 → SimplexCategory, k 0 = ⦋0⦌ →
        IsCompleteSegalSpace (potentialNerve.slice 1 k)) ∧
      ¬ IsCompleteNFoldSegal potentialNerve :=
  ⟨⟨isSegalSpace_potentialNerve_slice, fun i k l =>
      (isWeakEquivalence_discrete_map_iff _).2 (bijective_potentialSet_freeze i k l)⟩,
    isCompleteSegalSpace_potentialNerve_slice_zero,
    fun k hk => isCompleteSegalSpace_potentialNerve_slice_one_of_len k
      (congrArg SimplexCategory.len hk),
    fun h => not_isCompleteSegalSpace_potentialNerve_slice_one
      (zeroAfter (1 : Fin 2) fun _ => ⦋1⦌) rfl (h.2.2 1 fun _ => ⦋1⦌)⟩

/-- Completeness in a direction is asked only where the later indices are `0`. The 2-category with
one object, one 1-morphism and the elements of a nontrivial commutative group `G` as 2-morphisms,
the double delooping of `G`, is complete in the first direction, where its objects and 1-morphisms
form a point, although the slice in this direction over the second index `1` is the nerve of `G`,
which is not complete. The second direction over the first index `1` is the nerve of `G` as well,
so the double delooping is no complete 2-fold Segal space. -/
theorem satisfiesCSS_zero_bar_and_not_isCompleteSegalSpace_slice (G : Type u) [AddCommGroup G]
    [Nontrivial G] :
    IsNFoldSegal (bar 2 G) ∧ SatisfiesCSS (bar 2 G) 0 ∧
      ¬ IsCompleteSegalSpace ((bar 2 G).slice 0 fun _ => ⦋1⦌) ∧
      ¬ IsCompleteNFoldSegal (bar 2 G) :=
  ⟨bar_isNFoldSegal G, fun _ => isCompleteSegalSpace_bar_two_slice G _ rfl,
    not_isCompleteSegalSpace_bar_slice G 0 _ fun _ _ => rfl,
    fun h => not_isCompleteSegalSpace_bar_slice G 1 (zeroAfter 1 fun _ => ⦋1⦌)
      (fun j hj => by fin_cases j <;> simp_all [zeroAfter]) (h.2.2 1 _)⟩

/-! ### The iterative form

An (n+1)-uple simplicial space `X` is a simplicial object `a ↦ (k ↦ X_{a, k})` in n-uple
simplicial spaces. The three conditions for `X` are expressed through the Segal condition in the
first direction and the conditions for the n-uple simplicial spaces `k ↦ X_{a, k}`; together
with the case without directions this determines them for every `n`.
-/

section Iterative

variable {n : ℕ}

/-- The functor putting a fixed simplex `a` in front of a multi-index. -/
def frontIndex (a : SimplexCategory) :
    (Fin n → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) :=
  Functor.pi' (Fin.cases ((Functor.const _).obj a)
    fun j => Pi.eval (fun _ : Fin n => SimplexCategory) j)

/-- The functor forgetting the first entry of a multi-index. -/
def dropFirstIndex : (Fin (n + 1) → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun j => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ

/-- The n-uple simplicial space `k ↦ X_{a, k}` of an (n+1)-uple simplicial space `X`. -/
def atFirstIndex (X : NUpleSimplicialSpace.{u} (n + 1)) (a : SimplexCategory) :
    NUpleSimplicialSpace.{u} n :=
  (frontIndex a).op ⋙ X

/-- Inserting a simplex at place `j` and then putting `a` in front is inserting it at place
`j + 1` of the multi-index with `a` in front. -/
theorem sliceFunctor_comp_frontIndex (j : Fin n) (k : Fin n → SimplexCategory)
    (a : SimplexCategory) :
    sliceFunctor j k ⋙ frontIndex a = sliceFunctor j.succ (Fin.cons a k) := by
  refine Functor.pi_ext _ _ fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · show sliceFunctor j k ⋙ (Functor.const _).obj a =
      if (0 : Fin (n + 1)) = j.succ then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj a
    rw [if_neg (Fin.succ_ne_zero j).symm]
    rfl
  · show (if i = j then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (k i)) =
      if i.succ = j.succ then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (k i)
    simp only [Fin.succ_inj]

/-- Freezing at place `j` and then putting `a` in front is putting `a` in front and then
freezing at place `j + 1`. -/
theorem freezeFunctor_comp_frontIndex (j : Fin n) (k : Fin n → SimplexCategory)
    (a : SimplexCategory) :
    freezeFunctor j k ⋙ frontIndex a = frontIndex a ⋙ freezeFunctor j.succ (Fin.cons a k) := by
  refine Functor.pi_ext _ _ fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · show freezeFunctor j k ⋙ (Functor.const _).obj a =
      frontIndex a ⋙ (if (0 : Fin (n + 1)) < j.succ then (Functor.const _).obj a
        else if (0 : Fin (n + 1)) = j.succ then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0)
    rw [if_pos (Fin.succ_pos j)]
    rfl
  · show (if i < j then (Functor.const _).obj (k i)
        else if i = j then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin n => SimplexCategory) i) =
      frontIndex a ⋙ (if i.succ < j.succ then (Functor.const _).obj (k i)
        else if i.succ = j.succ then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) i.succ)
    simp only [Fin.succ_lt_succ_iff, Fin.succ_inj]
    split_ifs <;> rfl

/-- Freezing at the first place forgets the first entry and puts `⦋0⦌` in front. -/
theorem freezeFunctor_zero (k : Fin (n + 1) → SimplexCategory) :
    freezeFunctor 0 k = dropFirstIndex ⋙ frontIndex ⦋0⦌ := by
  refine Functor.pi_ext _ _ fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · show (if (0 : Fin (n + 1)) < 0 then (Functor.const _).obj (k 0)
        else if (0 : Fin (n + 1)) = 0 then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0) =
      dropFirstIndex ⋙ (Functor.const _).obj ⦋0⦌
    rw [if_neg (lt_irrefl _), if_pos rfl]
    rfl
  · show (if i.succ < 0 then (Functor.const _).obj (k i.succ)
        else if i.succ = 0 then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) i.succ) = _
    rw [if_neg (Fin.not_lt_zero _), if_neg (Fin.succ_ne_zero i)]
    rfl

/-- Freezing at place `j + 1` is forgetting the first entry, freezing at place `j`, and
putting the fixed first entry back in front. -/
theorem freezeFunctor_succ (j : Fin n) (k : Fin (n + 1) → SimplexCategory) :
    freezeFunctor j.succ k =
      dropFirstIndex ⋙ freezeFunctor j (fun i => k i.succ) ⋙ frontIndex (k 0) := by
  refine Functor.pi_ext _ _ fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · show (if (0 : Fin (n + 1)) < j.succ then (Functor.const _).obj (k 0)
        else if (0 : Fin (n + 1)) = j.succ then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0) =
      (dropFirstIndex ⋙ freezeFunctor j fun i => k i.succ) ⋙ (Functor.const _).obj (k 0)
    rw [if_pos (Fin.succ_pos j)]
    rfl
  · show (if i.succ < j.succ then (Functor.const _).obj (k i.succ)
        else if i.succ = j.succ then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) i.succ) =
      dropFirstIndex ⋙ (if i < j then (Functor.const _).obj (k i.succ)
        else if i = j then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin n => SimplexCategory) i)
    simp only [Fin.succ_lt_succ_iff, Fin.succ_inj]
    split_ifs <;> rfl

/-- The slices of `k ↦ X_{a, k}` are the slices of `X` in the later directions. -/
theorem slice_atFirstIndex (X : NUpleSimplicialSpace.{u} (n + 1)) (a : SimplexCategory)
    (j : Fin n) (k : Fin n → SimplexCategory) :
    (atFirstIndex X a).slice j k = X.slice j.succ (Fin.cons a k) := by
  show (sliceFunctor j k ⋙ frontIndex a).op ⋙ X = _
  rw [sliceFunctor_comp_frontIndex]
  rfl

/-- Freezing indices of `k ↦ X_{a, k}` is freezing indices of `X` behind the first one. -/
theorem freeze_atFirstIndex (X : NUpleSimplicialSpace.{u} (n + 1)) (a : SimplexCategory)
    (j : Fin n) (k : Fin n → SimplexCategory) :
    (freezeFunctor j k).op ⋙ atFirstIndex X a =
      (frontIndex a).op ⋙ (freezeFunctor j.succ (Fin.cons a k)).op ⋙ X := by
  show (freezeFunctor j k ⋙ frontIndex a).op ⋙ X = _
  rw [freezeFunctor_comp_frontIndex]
  rfl

/-- Freezing the first index of `X` at `0` gives `k ↦ X_{0, k}`, the first index ignored. -/
theorem freeze_zero_comp (X : NUpleSimplicialSpace.{u} (n + 1))
    (k : Fin (n + 1) → SimplexCategory) :
    (freezeFunctor 0 k).op ⋙ X = dropFirstIndex.op ⋙ atFirstIndex X ⦋0⦌ := by
  rw [freezeFunctor_zero]
  rfl

/-- Freezing a later index of `X` is freezing an index of `k ↦ X_{a, k}`. -/
theorem freeze_succ_comp (X : NUpleSimplicialSpace.{u} (n + 1)) (j : Fin n)
    (k : Fin (n + 1) → SimplexCategory) :
    (freezeFunctor j.succ k).op ⋙ X =
      dropFirstIndex.op ⋙ (freezeFunctor j fun i => k i.succ).op ⋙ atFirstIndex X (k 0) := by
  rw [freezeFunctor_succ]
  rfl

/-- A diagram is essentially constant exactly when all its structure maps are weak homotopy
equivalences. -/
theorem isEssentiallyConstant_iff_forall_map (Z : NUpleSimplicialSpace.{u} n) :
    IsEssentiallyConstant Z ↔
      ∀ {k l : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ l), IsWeakEquivalence (Z.map f) := by
  refine ⟨fun h k l f => ?_, fun h k => h _⟩
  have e : (toZero k.unop).op ≫ f = (toZero l.unop).op :=
    Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
  have hl := h l.unop
  rw [← e, Z.map_comp] at hl
  exact IsWeakEquivalence.of_comp_left (h k.unop) hl

/-- Reindexing an essentially constant diagram along any functor of multi-indices gives an
essentially constant diagram. -/
theorem IsEssentiallyConstant.comp {m : ℕ} {Z : NUpleSimplicialSpace.{u} n}
    (h : IsEssentiallyConstant Z) (G : (Fin m → SimplexCategory) ⥤ (Fin n → SimplexCategory)) :
    IsEssentiallyConstant (G.op ⋙ Z) :=
  (isEssentiallyConstant_iff_forall_map _).2 fun f =>
    (isEssentiallyConstant_iff_forall_map Z).1 h (G.op.map f)

/-- The iterative form of the n-uple Segal condition: an (n+1)-uple simplicial space `X` is an
(n+1)-uple Segal space exactly when it satisfies the Segal condition in its first direction and
every `k ↦ X_{a, k}` is an n-uple Segal space. -/
theorem isNUpleSegal_succ_iff (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsNUpleSegal X ↔
      (∀ k : Fin (n + 1) → SimplexCategory, IsSegalSpace (X.slice 0 k)) ∧
        ∀ a : SimplexCategory, IsNUpleSegal (atFirstIndex X a) := by
  constructor
  · intro h
    refine ⟨h 0, fun a j k => ?_⟩
    rw [slice_atFirstIndex]
    exact h j.succ (Fin.cons a k)
  · rintro ⟨h0, hs⟩ i k
    refine Fin.cases (h0 k) (fun j => ?_) i
    have := hs (k 0) j (fun i => k i.succ)
    rw [slice_atFirstIndex] at this
    have e : (Fin.cons (k 0) fun i => k i.succ : Fin (n + 1) → SimplexCategory) = k :=
      Fin.cons_self_tail k
    rwa [e] at this

/-- The iterative form of the n-fold Segal condition: an (n+1)-uple simplicial space `X` is an
(n+1)-fold Segal space exactly when it satisfies the Segal condition in its first direction,
every `k ↦ X_{a, k}` is an n-fold Segal space, and `k ↦ X_{0, k}` is essentially constant. -/
theorem isNFoldSegal_succ_iff (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsNFoldSegal X ↔
      (∀ k : Fin (n + 1) → SimplexCategory, IsSegalSpace (X.slice 0 k)) ∧
        (∀ a : SimplexCategory, IsNFoldSegal (atFirstIndex X a)) ∧
        IsEssentiallyConstant (atFirstIndex X ⦋0⦌) := by
  constructor
  · rintro ⟨hS, hG⟩
    have hS' := (isNUpleSegal_succ_iff X).1 hS
    refine ⟨hS'.1, fun a => ⟨hS'.2 a, fun j k => ?_⟩, ?_⟩
    · rw [freeze_atFirstIndex]
      exact (hG j.succ (Fin.cons a k)).comp (frontIndex a)
    · have := (hG 0 (zeroIndex (n + 1))).comp (frontIndex ⦋0⦌)
      rw [freeze_zero_comp] at this
      exact this
  · rintro ⟨h0, hs, hc⟩
    refine ⟨(isNUpleSegal_succ_iff X).2 ⟨h0, fun a => (hs a).1⟩, fun i k => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [freeze_zero_comp]
      exact hc.comp dropFirstIndex
    · rw [freeze_succ_comp]
      exact ((hs (k 0)).2 j fun i => k i.succ).comp dropFirstIndex

/-- Cutting a multi-index off behind a later place does not touch its first entry. -/
theorem zeroAfter_succ_cons (j : Fin n) (a : SimplexCategory) (k : Fin n → SimplexCategory) :
    zeroAfter j.succ (Fin.cons a k : Fin (n + 1) → SimplexCategory) =
      Fin.cons a (zeroAfter j k) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [zeroAfter]
  · simp [zeroAfter, Fin.succ_lt_succ_iff]

/-- The slice in the first direction at a multi-index cut off behind the first place is the
slice at the zero multi-index. -/
theorem slice_zero_zeroAfter (X : NUpleSimplicialSpace.{u} (n + 1))
    (k : Fin (n + 1) → SimplexCategory) :
    X.slice 0 (zeroAfter 0 k) = X.slice 0 (zeroIndex (n + 1)) := by
  have e : sliceFunctor 0 (zeroAfter 0 k) = sliceFunctor 0 (zeroIndex (n + 1)) := by
    refine Functor.pi_ext _ _ fun i => ?_
    refine Fin.cases rfl (fun i => ?_) i
    show (if i.succ = 0 then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj (zeroAfter 0 k i.succ)) =
      if i.succ = 0 then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj ⦋0⦌
    rw [if_neg (Fin.succ_ne_zero i), if_neg (Fin.succ_ne_zero i)]
    simp [zeroAfter]
  show (sliceFunctor 0 (zeroAfter 0 k)).op ⋙ X = _
  rw [e]
  rfl

/-- The iterative form of completeness: an (n+1)-fold Segal space `X` is complete exactly when
every `k ↦ X_{a, k}` is a complete n-fold Segal space and the simplicial space
`a ↦ X_{a, 0, …, 0}` is a complete Segal space. -/
theorem isCompleteNFoldSegal_succ_iff_atFirstIndex (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsCompleteNFoldSegal X ↔
      IsNFoldSegal X ∧ (∀ a : SimplexCategory, IsCompleteNFoldSegal (atFirstIndex X a)) ∧
        IsCompleteSegalSpace (X.slice 0 fun _ => ⦋0⦌) := by
  constructor
  · rintro ⟨hF, hK, hC⟩
    refine ⟨hF, fun a => ⟨((isNFoldSegal_succ_iff X).1 hF).2.1 a, fun k => hK _, fun j k => ?_⟩,
      ?_⟩
    · rw [slice_atFirstIndex, ← zeroAfter_succ_cons]
      exact hC j.succ (Fin.cons a k)
    · rw [← slice_zero_zeroAfter X (zeroIndex (n + 1))]
      exact hC 0 _
  · rintro ⟨hF, hA, h0⟩
    refine (isCompleteNFoldSegal_succ_iff X).2 ⟨hF, fun i k => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [slice_zero_zeroAfter]
      exact h0
    · have := (hA (k 0)).2.2 j (fun i => k i.succ)
      rw [slice_atFirstIndex, ← zeroAfter_succ_cons] at this
      have e : (Fin.cons (k 0) fun i => k i.succ : Fin (n + 1) → SimplexCategory) = k :=
        Fin.cons_self_tail k
      rwa [e] at this

end Iterative

end HigherCat

namespace HigherCat

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### Globularity above every earlier index -/

/-- The functor forgetting the middle entry of a multi-index of length three. -/
def dropMiddleIndex : (Fin 3 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory) :=
  Functor.pi' fun j => Pi.eval (fun _ : Fin 3 => SimplexCategory) (![0, 2] j)

/-- Globularity is asked above every value of the earlier indices. The double nerve of the
2-category with one object, the natural numbers as 1-morphisms and one 2-morphism between any
two, placed in the first and third of three directions, is a 3-uple Segal space and is
essentially constant after a `0` wherever the earlier indices are `0`, but it is no 3-fold Segal
space: above a 1-morphism it still depends on the third index. -/
theorem not_isNFoldSegal_dropMiddleIndex_potentialNerve :
    IsNUpleSegal (dropMiddleIndex.op ⋙ potentialNerve) ∧
      (∀ i : Fin 3, IsEssentiallyConstant
        ((freezeFunctor i (zeroIndex 3)).op ⋙ dropMiddleIndex.op ⋙ potentialNerve)) ∧
      ¬ IsNFoldSegal (dropMiddleIndex.op ⋙ potentialNerve) := by
  refine ⟨fun i k => ?_, fun i => ?_, fun h => ?_⟩
  · fin_cases i
    · have e : sliceFunctor 0 k ⋙ dropMiddleIndex = sliceFunctor 0 fun j => k (![0, 2] j) :=
        Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl
      show IsSegalSpace ((sliceFunctor 0 k ⋙ dropMiddleIndex).op ⋙ potentialNerve)
      rw [e]
      exact isSegalSpace_potentialNerve_slice 0 _
    · have e : sliceFunctor 1 k ⋙ dropMiddleIndex =
          (Functor.const _).obj fun j => k (![0, 2] j) :=
        Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl
      show IsSegalSpace ((sliceFunctor 1 k ⋙ dropMiddleIndex).op ⋙ potentialNerve)
      rw [e]
      have : SSet.KanComplex (potentialNerve.obj (op fun j => k (![0, 2] j))) :=
        discrete_kanComplex _
      have e' : ((Functor.const SimplexCategory).obj fun j => k (![0, 2] j)).op ⋙ potentialNerve =
          (Functor.const _).obj (potentialNerve.obj (op fun j => k (![0, 2] j))) :=
        CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp
      rw [e']
      exact isSegalSpace_const _
    · have e : sliceFunctor 2 k ⋙ dropMiddleIndex = sliceFunctor 1 fun j => k (![0, 2] j) :=
        Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl
      show IsSegalSpace ((sliceFunctor 2 k ⋙ dropMiddleIndex).op ⋙ potentialNerve)
      rw [e]
      exact isSegalSpace_potentialNerve_slice 1 _
  · show IsEssentiallyConstant
      ((freezeFunctor i (zeroIndex 3) ⋙ dropMiddleIndex).op ⋙ potentialNerve)
    have e : freezeFunctor i (zeroIndex 3) ⋙ dropMiddleIndex =
        dropMiddleIndex ⋙ freezeFunctor (if i = 2 then 1 else 0) (zeroIndex 2) :=
      Functor.pi_ext _ _ fun j => by fin_cases i <;> fin_cases j <;> rfl
    rw [e]
    have hG : IsEssentiallyConstant
        ((freezeFunctor (if i = 2 then 1 else 0) (zeroIndex 2)).op ⋙ potentialNerve) :=
      fun l => (isWeakEquivalence_discrete_map_iff _).2 (bijective_potentialSet_freeze _ _ l)
    exact hG.comp dropMiddleIndex
  · obtain ⟨c, hc⟩ := ((isWeakEquivalence_discrete_map_iff _).1
      (h.2 1 (fun _ => ⦋1⦌) fun _ => ⦋1⦌)).2
        fun t : Fin 2 => if t = 0 then Potential.zero 1 else Potential.single 1
    have h0 := congrArg (fun p : Potential 1 => p.1 1) (congrFun hc (0 : Fin 2))
    have h1 := congrArg (fun p : Potential 1 => p.1 1) (congrFun hc (1 : Fin 2))
    exact absurd (h0.symm.trans h1) (by decide)

end HigherCat
