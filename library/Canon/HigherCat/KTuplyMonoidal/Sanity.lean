import Canon.HigherCat.KTuplyMonoidal
import Canon.HigherCat.KMonoidal.Sanity
import Canon.Lemmas.HigherCat.BicharacterBraiding
import Canon.Lemmas.HigherCat.DiscreteTwoDelooping
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.Nerve
import Mathlib.Data.ZMod.Basic

/-!
# Tests of k-tuply monoidal n-categories

* The re-indexing: the first `k` entries of a shifted multi-index are `1` and the others are
  those of the multi-index; for small `k` it is the multi-index of the iterated looping.
* The first entries of the periodic table: a monoid is a 1-tuply monoidal 0-category, a
  commutative monoid a k-tuply monoidal 0-category for every `k`, and a partially ordered
  commutative monoid a k-tuply monoidal 1-category for every `k`.
* The n-category underneath is a complete n-fold Segal space; a 0-tuply monoidal n-category is
  an n-category and nothing more; a (k+1)-tuply monoidal 0-category is k-tuply monoidal.
* Only one object: the delooping has weakly contractible spaces of `j`-morphisms for `j < k`,
  the empty set is not k-tuply monoidal for `k ≥ 1`, and the simplicial interval never is.
* A monoidal or braided monoidal `(∞, 1)`-category is the looping of its delooping.
* The structure is extra structure: the set with two elements carries two 1-tuply monoidal
  structures with deloopings that are not isomorphic.
* Braided and not symmetric: a bicharacter gives a 2-tuply monoidal 1-category; for the
  multiplication of integers the Eckmann–Hilton argument run round twice gives a loop that does
  not contract, while it contracts for ordered commutative monoids.
* Two products commute: a monoid that is the first direction of a discrete 2-fold delooping is
  commutative, so the permutations of three letters are 1-tuply and not 2-tuply monoidal.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {n : ℕ}

/-! ### The re-indexing -/

/-- The first `k` entries of a shifted multi-index are constant at `⦋1⦌`. -/
theorem shiftIndexFunctor_comp_eval_castAdd (k n : ℕ) (i : Fin k) :
    shiftIndexFunctor k n ⋙ Pi.eval (fun _ : Fin (k + n) => SimplexCategory) (Fin.castAdd n i) =
      (Functor.const _).obj ⦋1⦌ := by
  show Fin.addCases (motive := fun _ => (Fin n → SimplexCategory) ⥤ SimplexCategory)
    (fun _ => (Functor.const _).obj ⦋1⦌) (fun j => Pi.eval (fun _ : Fin n => SimplexCategory) j)
    (Fin.castAdd n i) = _
  rw [Fin.addCases_left]

/-- The last `n` entries of a shifted multi-index are the entries of the multi-index, and a
morphism of multi-indices acts on them as before. -/
theorem shiftIndexFunctor_comp_eval_natAdd (k n : ℕ) (j : Fin n) :
    shiftIndexFunctor k n ⋙ Pi.eval (fun _ : Fin (k + n) => SimplexCategory) (Fin.natAdd k j) =
      Pi.eval (fun _ : Fin n => SimplexCategory) j := by
  show Fin.addCases (motive := fun _ => (Fin n → SimplexCategory) ⥤ SimplexCategory)
    (fun _ => (Functor.const _).obj ⦋1⦌) (fun j => Pi.eval (fun _ : Fin n => SimplexCategory) j)
    (Fin.natAdd k j) = _
  rw [Fin.addCases_right]

/-- Each of the first `k` entries of a shifted multi-index is `⦋1⦌`. -/
theorem shiftIndexFunctor_obj_castAdd (k : ℕ) (K : Fin n → SimplexCategory) (i : Fin k) :
    (shiftIndexFunctor k n).obj K (Fin.castAdd n i) = ⦋1⦌ :=
  congrArg (fun F : (Fin n → SimplexCategory) ⥤ SimplexCategory => F.obj K)
    (shiftIndexFunctor_comp_eval_castAdd k n i)

/-- The entry `k + j` of a shifted multi-index is the entry `j` of the multi-index. -/
theorem shiftIndexFunctor_obj_natAdd (k : ℕ) (K : Fin n → SimplexCategory) (j : Fin n) :
    (shiftIndexFunctor k n).obj K (Fin.natAdd k j) = K j :=
  congrArg (fun F : (Fin n → SimplexCategory) ⥤ SimplexCategory => F.obj K)
    (shiftIndexFunctor_comp_eval_natAdd k n j)

/-- Without any direction left, the shifted multi-index is `(1, …, 1)`. -/
theorem shiftIndexFunctor_obj_zero (k : ℕ) (K : Fin 0 → SimplexCategory) :
    (shiftIndexFunctor k 0).obj K = fun _ => ⦋1⦌ := by
  funext i
  exact shiftIndexFunctor_obj_castAdd k K i

/-- With one direction left, the shifted multi-index is got by inserting the entry at the last
place of `(1, …, 1)`. -/
theorem shiftIndexFunctor_one (k : ℕ) :
    shiftIndexFunctor k 1 = Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙
      sliceFunctor (Fin.last k) (fun _ => ⦋1⦌) := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    rw [shiftIndexFunctor_comp_eval_castAdd]
    show _ = Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙
      (if Fin.castAdd 1 i = Fin.last k then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj ⦋1⦌)
    rw [if_neg (fun h => absurd (congrArg Fin.val h) (by simp; omega))]
    rfl
  | right j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [shiftIndexFunctor_comp_eval_natAdd]
    show _ = Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙
      (if Fin.natAdd k (0 : Fin 1) = Fin.last k then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj ⦋1⦌)
    rw [if_pos (Fin.ext (by simp))]
    rfl

/-- With one collapsed direction and one direction left, the shifted multi-index is the
multi-index of the looping: that of the 1-morphisms in the first direction. -/
theorem loopIndex_one_eq_shiftIndexFunctor_obj (K : Fin 1 → SimplexCategory) :
    NUpleSimplicialSpace.loopIndex 1 K = (shiftIndexFunctor 1 1).obj K := by
  funext i
  fin_cases i <;> rfl

/-- With two collapsed directions and one direction left, the shifted multi-index is the
multi-index of the 2-fold looping. -/
theorem loopIndex_two_eq_shiftIndexFunctor_obj (K : Fin 1 → SimplexCategory) :
    NUpleSimplicialSpace.loopIndex 2 K = (shiftIndexFunctor 2 1).obj K := by
  funext i
  fin_cases i <;> rfl

/-- Inserting a simplex at a place of a multi-index commutes with the shift. -/
theorem sliceFunctor_comp_shiftIndexFunctor (k : ℕ) (j : Fin n) (K : Fin n → SimplexCategory) :
    sliceFunctor j K ⋙ shiftIndexFunctor k n =
      sliceFunctor (Fin.natAdd k j) ((shiftIndexFunctor k n).obj K) := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    rw [Functor.assoc, shiftIndexFunctor_comp_eval_castAdd]
    show _ = (if Fin.castAdd n i = Fin.natAdd k j then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj ((shiftIndexFunctor k n).obj K (Fin.castAdd n i)))
    rw [if_neg (fun h => absurd (congrArg Fin.val h) (by simp; omega)),
      shiftIndexFunctor_obj_castAdd]
    rfl
  | right j' =>
    rw [Functor.assoc, shiftIndexFunctor_comp_eval_natAdd]
    show (if j' = j then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (K j')) =
      (if Fin.natAdd k j' = Fin.natAdd k j then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj ((shiftIndexFunctor k n).obj K (Fin.natAdd k j')))
    rw [shiftIndexFunctor_obj_natAdd]
    simp only [Fin.natAdd_inj]

/-- Freezing the entries up to a place of a multi-index commutes with the shift. -/
theorem freezeFunctor_comp_shiftIndexFunctor (k : ℕ) (j : Fin n) (K : Fin n → SimplexCategory) :
    freezeFunctor j K ⋙ shiftIndexFunctor k n =
      shiftIndexFunctor k n ⋙
        freezeFunctor (Fin.natAdd k j) ((shiftIndexFunctor k n).obj K) := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    rw [Functor.assoc, shiftIndexFunctor_comp_eval_castAdd]
    show _ = shiftIndexFunctor k n ⋙
      (if Fin.castAdd n i < Fin.natAdd k j then
        (Functor.const _).obj ((shiftIndexFunctor k n).obj K (Fin.castAdd n i))
      else if Fin.castAdd n i = Fin.natAdd k j then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (k + n) => SimplexCategory) (Fin.castAdd n i))
    rw [if_pos (Fin.lt_def.2 (by simp; omega)), shiftIndexFunctor_obj_castAdd]
    rfl
  | right j' =>
    rw [Functor.assoc, shiftIndexFunctor_comp_eval_natAdd]
    show (if j' < j then (Functor.const _).obj (K j')
        else if j' = j then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin n => SimplexCategory) j') =
      shiftIndexFunctor k n ⋙
        (if Fin.natAdd k j' < Fin.natAdd k j then
          (Functor.const _).obj ((shiftIndexFunctor k n).obj K (Fin.natAdd k j'))
        else if Fin.natAdd k j' = Fin.natAdd k j then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (k + n) => SimplexCategory) (Fin.natAdd k j'))
    rw [shiftIndexFunctor_obj_natAdd]
    simp only [Fin.natAdd_lt_natAdd_iff, Fin.natAdd_inj]
    by_cases h1 : j' < j
    · rw [if_pos h1, if_pos h1]
      rfl
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : j' = j
      · rw [if_pos h2, if_pos h2]
        rfl
      · rw [if_neg h2, if_neg h2, shiftIndexFunctor_comp_eval_natAdd]

/-- Putting zeros after a place of a multi-index commutes with the shift. -/
theorem zeroAfter_natAdd_shiftIndexFunctor (k : ℕ) (j : Fin n) (K : Fin n → SimplexCategory) :
    zeroAfter (Fin.natAdd k j) ((shiftIndexFunctor k n).obj K) =
      (shiftIndexFunctor k n).obj (zeroAfter j K) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    show (if Fin.natAdd k j < Fin.castAdd n i then ⦋0⦌
      else (shiftIndexFunctor k n).obj K (Fin.castAdd n i)) = _
    rw [if_neg (fun h => absurd (Fin.lt_def.1 h) (by simp; omega)),
      shiftIndexFunctor_obj_castAdd, shiftIndexFunctor_obj_castAdd]
  | right j' =>
    show (if Fin.natAdd k j < Fin.natAdd k j' then ⦋0⦌
      else (shiftIndexFunctor k n).obj K (Fin.natAdd k j')) = _
    rw [shiftIndexFunctor_obj_natAdd, shiftIndexFunctor_obj_natAdd]
    show _ = if j < j' then ⦋0⦌ else K j'
    simp only [Fin.natAdd_lt_natAdd_iff]

/-! ### Sets: monoids and commutative monoids -/

/-- Any two multi-indices of length `0` are equal. -/
theorem op_eq_of_dimZero (L L' : (Fin 0 → SimplexCategory)ᵒᵖ) : L = L' :=
  Opposite.unop_injective (funext fun i => i.elim0)

/-- Any two morphisms of multi-indices of length `0` are equal. -/
theorem hom_eq_of_dimZero {L L' : (Fin 0 → SimplexCategory)ᵒᵖ} (f g : L ⟶ L') : f = g :=
  Quiver.Hom.unop_inj (funext fun i => i.elim0)

/-- An isomorphism of 0-uple simplicial spaces from an isomorphism of their only levels. -/
def isoOfDimZero {X Y : NUpleSimplicialSpace.{u} 0} (K : Fin 0 → SimplexCategory)
    (e : X.obj (op K) ≅ Y.obj (op K)) : X ≅ Y :=
  NatIso.ofComponents
    (fun L => X.mapIso (eqToIso (op_eq_of_dimZero L (op K))) ≪≫ e ≪≫
      Y.mapIso (eqToIso (op_eq_of_dimZero (op K) L)))
    (fun {L L'} f => by
      dsimp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
      rw [← Category.assoc, ← X.map_comp, Category.assoc, Category.assoc, ← Y.map_comp,
        hom_eq_of_dimZero (f ≫ eqToHom (op_eq_of_dimZero L' (op K)))
          (eqToHom (op_eq_of_dimZero L (op K))),
        hom_eq_of_dimZero (eqToHom (op_eq_of_dimZero (op K) L) ≫ f)
          (eqToHom (op_eq_of_dimZero (op K) L'))])

/-- The edges of the nerve of a monoid are its elements. -/
def nerveSingleObjEdgeEquiv (M : Type u) [Monoid M] : (nerve (SingleObj M)) _⦋1⦌ ≃ M where
  toFun := GroupNerve.elt
  invFun g := ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) g
  left_inv e := ComposableArrows.ext₁ rfl rfl (by simp [GroupNerve.elt])
  right_inv g := GroupNerve.elt_mk₁ g

/-- A monoid `M` is a 1-tuply monoidal 0-category: the discrete space of its elements, with the
nerve of `M`, a category with one object, as delooping. -/
def KTuplyMonoidalStructure.ofMonoid (M : Type u) [Monoid M] :
    KTuplyMonoidalStructure 1 (NUpleSimplicialSpace.const 0 (discrete.obj M)) where
  delooping := NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete)
  isKMonoidal := isKMonoidal_nerve_singleObj M
  shiftIso := isoOfDimZero (zeroIndex 0)
    (discrete.mapIso (Equiv.toIso (nerveSingleObjEdgeEquiv M)))

/-- The integers modulo 2 under addition are a 1-tuply monoidal 0-category. -/
theorem nonempty_kTuplyMonoidalStructure_one_zmod_two :
    Nonempty (KTuplyMonoidalStructure 1
      (NUpleSimplicialSpace.const 0 (discrete.obj (Multiplicative (ZMod 2))))) :=
  ⟨KTuplyMonoidalStructure.ofMonoid _⟩

/-- A commutative monoid `A` is a k-tuply monoidal 0-category for every `k`: the discrete space
of its elements, with the k-fold bar construction of `A` as delooping. -/
def KTuplyMonoidalStructure.ofAddCommMonoid (k : ℕ) (A : Type u) [AddCommMonoid A] :
    KTuplyMonoidalStructure k (NUpleSimplicialSpace.const 0 (discrete.obj A)) where
  delooping := bar k A
  isKMonoidal := isKMonoidal_bar A 0
  shiftIso := isoOfDimZero (zeroIndex 0)
    (eqToIso (congrArg (fun L => (bar k A).obj (op L)) (shiftIndexFunctor_obj_zero k _)) ≪≫
      discrete.mapIso (Equiv.toIso (barSet.cubeEquiv A)))

/-! ### Categories: partially ordered commutative monoids -/

/-- A partially ordered commutative monoid `P`, a symmetric monoidal category with at most one
morphism between two objects, is a k-tuply monoidal 1-category for every `k`: the nerve of the
order, with the ordered bar construction of `P` as delooping. -/
def KTuplyMonoidalStructure.ofOrdered (k : ℕ) (P : Type u) [AddCommMonoid P] [PartialOrder P]
    [IsOrderedAddMonoid P] :
    KTuplyMonoidalStructure k (NUpleSimplicialSpace.ofSimplicial.obj (nerve P ⋙ discrete)) where
  delooping := orderedBar k P
  isKMonoidal := isKMonoidal_orderedBar P
  shiftIso := eqToIso (by rw [shiftIndexFunctor_one]; rfl) ≪≫
    Functor.isoWhiskerLeft (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op
      (orderedBarSliceCubeIso P)

/-- The natural numbers with their order and addition are a 1-tuply monoidal 1-category, a
monoidal category. -/
theorem nonempty_kTuplyMonoidalStructure_one_nerve_nat :
    Nonempty (KTuplyMonoidalStructure 1
      (NUpleSimplicialSpace.ofSimplicial.obj (nerve ℕ ⋙ discrete))) :=
  ⟨KTuplyMonoidalStructure.ofOrdered 1 ℕ⟩

/-- The natural numbers with their order are a 0-tuply monoidal 1-category, a category. -/
theorem nonempty_kTuplyMonoidalStructure_zero_nerve_nat :
    Nonempty (KTuplyMonoidalStructure 0
      (NUpleSimplicialSpace.ofSimplicial.obj (nerve ℕ ⋙ discrete))) :=
  ⟨KTuplyMonoidalStructure.ofOrdered 0 ℕ⟩

/-! ### The n-category underneath -/

/-- The n-uple simplicial space under a k-tuply monoidal structure is a complete n-fold Segal
space: re-indexing an `(∞, n + k)`-category with one object up to (k-1)-morphisms gives an
`(∞, n)`-category. -/
theorem KTuplyMonoidalStructure.isCompleteNFoldSegal {k : ℕ} {D : NUpleSimplicialSpace.{u} n}
    (S : KTuplyMonoidalStructure k D) : IsCompleteNFoldSegal D := by
  refine IsCompleteNFoldSegal.of_iso S.shiftIso
    ⟨⟨fun j K => ?_, fun j K => ?_⟩, fun K => S.isKMonoidal.1.2.1 _, fun j K => ?_⟩
  · have e : NUpleSimplicialSpace.slice ((shiftIndexFunctor k n).op ⋙ S.delooping) j K =
        S.delooping.slice (Fin.natAdd k j) ((shiftIndexFunctor k n).obj K) := by
      show (sliceFunctor j K ⋙ shiftIndexFunctor k n).op ⋙ S.delooping = _
      rw [sliceFunctor_comp_shiftIndexFunctor]
      rfl
    rw [e]
    exact S.isKMonoidal.1.1.1 _ _
  · have hW := S.isKMonoidal.1.1.2 (Fin.natAdd k j) ((shiftIndexFunctor k n).obj K)
    have e : (freezeFunctor j K).op ⋙ (shiftIndexFunctor k n).op ⋙ S.delooping =
        (shiftIndexFunctor k n).op ⋙
          (freezeFunctor (Fin.natAdd k j) ((shiftIndexFunctor k n).obj K)).op ⋙ S.delooping := by
      show (freezeFunctor j K ⋙ shiftIndexFunctor k n).op ⋙ S.delooping = _
      rw [freezeFunctor_comp_shiftIndexFunctor]
      rfl
    rw [e]
    intro L
    have h1 := hW ((shiftIndexFunctor k n).obj L)
    have h2 := hW ((shiftIndexFunctor k n).obj (zeroIndex n))
    have e' : toZero ((shiftIndexFunctor k n).obj L) =
        (shiftIndexFunctor k n).map (toZero L) ≫
          toZero ((shiftIndexFunctor k n).obj (zeroIndex n)) :=
      funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
    rw [e', op_comp, Functor.map_comp] at h1
    exact h2.of_comp_left h1
  · have e : NUpleSimplicialSpace.slice ((shiftIndexFunctor k n).op ⋙ S.delooping) j
        (zeroAfter j K) =
        S.delooping.slice (Fin.natAdd k j)
          (zeroAfter (Fin.natAdd k j) ((shiftIndexFunctor k n).obj K)) := by
      show (sliceFunctor j (zeroAfter j K) ⋙ shiftIndexFunctor k n).op ⋙ S.delooping = _
      rw [sliceFunctor_comp_shiftIndexFunctor, zeroAfter_natAdd_shiftIndexFunctor]
      rfl
    rw [e]
    exact S.isKMonoidal.1.2.2.1 (Fin.natAdd k j) (by simp) _

/-- A k-tuply monoidal structure passes to an isomorphic n-uple simplicial space. -/
def KTuplyMonoidalStructure.ofIso {k : ℕ} {D D' : NUpleSimplicialSpace.{u} n}
    (S : KTuplyMonoidalStructure k D) (e : D ≅ D') : KTuplyMonoidalStructure k D' where
  delooping := S.delooping
  isKMonoidal := S.isKMonoidal
  shiftIso := S.shiftIso ≪≫ e

/-- A (k+1)-tuply monoidal 0-category is k-tuply monoidal: the level `(1, •, …, •)` of its
delooping is a delooping with one monoidal product forgotten. -/
def KTuplyMonoidalStructure.forget {k : ℕ} {D : NUpleSimplicialSpace.{u} 0}
    (S : KTuplyMonoidalStructure (k + 1) D) : KTuplyMonoidalStructure k D where
  delooping := (NUpleSimplicialSpace.curry (n := k) S.delooping).obj (op ⦋1⦌)
  isKMonoidal := IsKMonoidal.curry_obj_one (n := k) S.isKMonoidal
  shiftIso := isoOfDimZero (zeroIndex 0)
    (eqToIso (congrArg (fun L => S.delooping.obj (op L))
      (show (consAt k ⦋1⦌).obj ((shiftIndexFunctor k 0).obj (zeroIndex 0)) =
          (shiftIndexFunctor (k + 1) 0).obj (zeroIndex 0) by
        rw [shiftIndexFunctor_obj_zero, shiftIndexFunctor_obj_zero]
        exact funext (Fin.cases rfl fun _ => rfl))) ≪≫
      S.shiftIso.app (op (zeroIndex 0)))

/-! ### No monoidal product -/

/-- The multi-indices of length `0 + n` are those of length `n`. -/
def unshiftZeroFunctor (n : ℕ) : (Fin (0 + n) → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun j => Pi.eval (fun _ : Fin (0 + n) => SimplexCategory) (Fin.natAdd 0 j)

/-- Shifting by no entry and reading the multi-index back is the identity. -/
theorem shiftIndexFunctor_zero_comp_unshiftZeroFunctor (n : ℕ) :
    shiftIndexFunctor 0 n ⋙ unshiftZeroFunctor n = 𝟭 _ := by
  refine Functor.pi_ext _ _ fun j => ?_
  rw [Functor.assoc]
  show shiftIndexFunctor 0 n ⋙ Pi.eval (fun _ : Fin (0 + n) => SimplexCategory) (Fin.natAdd 0 j) =
    _
  rw [shiftIndexFunctor_comp_eval_natAdd]
  rfl

/-- Re-indexing along an identification of the index sets keeps hybrid Segal spaces. -/
theorem isHybrid_comp_of_eval {m n : ℕ} (h : m = n) (j : ℕ)
    (G : (Fin m → SimplexCategory) ⥤ (Fin n → SimplexCategory))
    (hG : ∀ i : Fin n, G ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) i =
      Pi.eval (fun _ : Fin m => SimplexCategory) (Fin.cast h.symm i))
    {D : NUpleSimplicialSpace.{u} n} (hD : IsHybrid j D) : IsHybrid j (G.op ⋙ D) := by
  subst h
  have e : G = 𝟭 _ := Functor.pi_ext _ _ fun i => by
    rw [hG]
    rfl
  subst e
  exact hD

/-- A 0-tuply monoidal n-category is an n-category and nothing more: an n-uple simplicial
space carries a 0-tuply monoidal structure exactly when it is a complete n-fold Segal space. -/
theorem nonempty_kTuplyMonoidalStructure_zero_iff (D : NUpleSimplicialSpace.{u} n) :
    Nonempty (KTuplyMonoidalStructure 0 D) ↔ IsCompleteNFoldSegal D := by
  refine ⟨fun ⟨S⟩ => S.isCompleteNFoldSegal, fun hD => ⟨⟨(unshiftZeroFunctor n).op ⋙ D, ?_, ?_⟩⟩⟩
  · refine (isKMonoidal_zero_iff _).2 (isHybrid_comp_of_eval (Nat.zero_add n) 0 _ (fun i => ?_)
      ((isHybrid_zero_iff D).2 hD))
    show Pi.eval (fun _ : Fin (0 + n) => SimplexCategory) (Fin.natAdd 0 i) = _
    congr 1
    exact Fin.ext (by simp)
  · exact eqToIso (by
      show (shiftIndexFunctor 0 n ⋙ unshiftZeroFunctor n).op ⋙ D = D
      rw [shiftIndexFunctor_zero_comp_unshiftZeroFunctor]
      rfl)

/-- The classifying space of the group with two elements, as a constant diagram in one
direction, is a 0-tuply monoidal 1-category: an `∞`-groupoid is an `(∞, 1)`-category. Its
space of objects is not weakly equivalent to a set. -/
theorem nonempty_kTuplyMonoidalStructure_zero_const_nerve_singleObj :
    Nonempty (KTuplyMonoidalStructure 0
      (NUpleSimplicialSpace.const 1 (nerve (SingleObj (Multiplicative (ZMod 2)))))) :=
  (nonempty_kTuplyMonoidalStructure_zero_iff _).2 ((isHybrid_zero_iff _).1
    ((isHybrid_zero_const_iff 1 _).2 (kanComplex_nerve_of_groupoid _)))

/-! ### Only one object -/

/-- The delooping of a (k+1)-tuply monoidal structure has a weakly contractible level
`(1, …, 1, 0, …, 0)` with `k` ones: it has only one `k`-morphism. -/
theorem KTuplyMonoidalStructure.isWeakEquivalence_toUnit_delooping {k : ℕ}
    {D : NUpleSimplicialSpace.{u} n} (S : KTuplyMonoidalStructure (k + 1) D) :
    IsWeakEquivalence
      (toUnit (S.delooping.obj (op fun i => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌))) :=
  (isJConnected_iff k S.delooping).1 (S.isKMonoidal.2 k rfl) ⟨k, by omega⟩ rfl
    (fun i => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌) (if_neg (lt_irrefl k))
    (fun _ ha => if_pos (Fin.lt_def.1 ha))

/-- The delooping of a k-tuply monoidal structure has only one `j`-morphism for every `j < k`,
not only for `j = k - 1`: its levels `(1, …, 1, 0, •, …, •)` with `j` ones are weakly
contractible. -/
theorem KTuplyMonoidalStructure.isJConnected_delooping {k : ℕ} {D : NUpleSimplicialSpace.{u} n}
    (S : KTuplyMonoidalStructure k D) {j : ℕ} (hj : j < k) : IsJConnected j S.delooping := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact (S.isKMonoidal.2 k' rfl).of_le S.isKMonoidal.1.1 (by omega) (by omega)

/-- The empty set is a 0-category, and it is not k-tuply monoidal for any `k ≥ 1`: a monoid has
a unit. -/
theorem isEmpty_kTuplyMonoidalStructure_succ_empty (k : ℕ) :
    IsEmpty (KTuplyMonoidalStructure (k + 1)
      (NUpleSimplicialSpace.const 0 (discrete.obj PEmpty.{u + 1}))) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨c, -⟩ := S.isWeakEquivalence_toUnit_delooping.bijective_mapπ₀.2
    (SSet.π₀.mk ((toUnit (Δ[0] : SSet.{u})).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨v, -⟩ := SSet.π₀.mk_surjective c
  let f : (shiftIndexFunctor (k + 1) 0).obj (zeroIndex 0) ⟶
      fun i : Fin (k + 1 + 0) => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌ :=
    fun a => SimplexCategory.const _ _ 0
  exact PEmpty.elim ((S.shiftIso.hom.app (op (zeroIndex 0))).app (op ⦋0⦌)
    ((S.delooping.map f.op).app (op ⦋0⦌) v))

/-- The empty set is not a 1-tuply monoidal 0-category: it is not a monoid. -/
theorem isEmpty_kTuplyMonoidalStructure_one_empty :
    IsEmpty (KTuplyMonoidalStructure 1
      (NUpleSimplicialSpace.const 0 (discrete.obj PEmpty.{1}))) :=
  isEmpty_kTuplyMonoidalStructure_succ_empty 0

/-- The simplicial interval, which is not a Kan complex, carries no k-tuply monoidal structure
for any `k`, in any number of directions: it is not a category of any dimension. -/
theorem isEmpty_kTuplyMonoidalStructure_const_stdSimplex (k n : ℕ) :
    IsEmpty (KTuplyMonoidalStructure k (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u}))) :=
  ⟨fun S => not_kanComplex_stdSimplex_one (S.isCompleteNFoldSegal.2.1 (zeroIndex n))⟩

/-- The simplicial interval, constant in one direction, is not a 0-tuply monoidal 1-category:
it is not a category. -/
theorem isEmpty_kTuplyMonoidalStructure_zero_const_stdSimplex :
    IsEmpty (KTuplyMonoidalStructure 0 (NUpleSimplicialSpace.const 1 (Δ[1] : SSet.{0}))) :=
  isEmpty_kTuplyMonoidalStructure_const_stdSimplex 0 1

/-! ### Looping the delooping -/

/-- A monoidal `(∞, 1)`-category is the looping of its delooping: for a 1-tuply monoidal
structure on a 1-uple simplicial space `D`, the cell map from the looping of the delooping at
any of its objects, followed by the identification with `D`, is a weak homotopy equivalence at
every level. -/
theorem KTuplyMonoidalStructure.isWeakEquivalence_toCell_comp_shiftIso
    {D : NUpleSimplicialSpace.{u} 1} (S : KTuplyMonoidalStructure 1 D) (x : S.delooping.Obj)
    (K : Fin 1 → SimplexCategory) :
    IsWeakEquivalence (NUpleSimplicialSpace.iteratedLooping.toCell 1 S.delooping x K ≫
      eqToHom (congrArg (fun L => S.delooping.obj (op L))
        (loopIndex_one_eq_shiftIndexFunctor_obj K)) ≫ S.shiftIso.hom.app (op K)) :=
  (S.isKMonoidal.isWeakEquivalence_toCell x K).comp (isWeakEquivalence_of_isIso _)

/-- A braided monoidal `(∞, 1)`-category is the double looping of its delooping: for a 2-tuply
monoidal structure on a 1-uple simplicial space `D`, the cell map from the 2-fold looping of
the delooping at any of its objects, followed by the identification with `D`, is a weak
homotopy equivalence at every level. -/
theorem KTuplyMonoidalStructure.isWeakEquivalence_toCell_two_comp_shiftIso
    {D : NUpleSimplicialSpace.{u} 1} (S : KTuplyMonoidalStructure 2 D) (x : S.delooping.Obj)
    (K : Fin 1 → SimplexCategory) :
    IsWeakEquivalence (NUpleSimplicialSpace.iteratedLooping.toCell 2 S.delooping x K ≫
      eqToHom (congrArg (fun L => S.delooping.obj (op L))
        (loopIndex_two_eq_shiftIndexFunctor_obj K)) ≫ S.shiftIso.hom.app (op K)) :=
  (S.isKMonoidal.isWeakEquivalence_toCell x K).comp (isWeakEquivalence_of_isIso _)

/-! ### The monoidal product is remembered -/

section MonoidIso

variable {M N : Type u} [Monoid M] [Monoid N]

/-- The map on simplices of dimension `j` underlying a map between the nerves of two monoids,
regarded as 1-uple simplicial spaces with discrete levels. -/
def nerveSimplexMap
    (φ : NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete) ⟶
      NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj N) ⋙ discrete)) (j : ℕ) :
    (nerve (SingleObj M)) _⦋j⦌ → (nerve (SingleObj N)) _⦋j⦌ :=
  (φ.app (op fun _ => ⦋j⦌)).app (op ⦋0⦌)

/-- The maps on simplices commute with the simplicial operators. -/
theorem nerveSimplexMap_map
    (φ : NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete) ⟶
      NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj N) ⋙ discrete)) {i j : ℕ}
    (θ : (⦋i⦌ : SimplexCategory) ⟶ ⦋j⦌) (x : (nerve (SingleObj M)) _⦋j⦌) :
    nerveSimplexMap φ i ((nerve (SingleObj M)).map θ.op x) =
      (nerve (SingleObj N)).map θ.op (nerveSimplexMap φ j x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x)
    (φ.naturality (X := op fun _ : Fin 1 => ⦋j⦌) (Y := op fun _ : Fin 1 => ⦋i⦌)
      (Quiver.Hom.op fun _ => θ))

/-- The map on elements underlying a map between the nerves of two monoids. -/
def nerveElementMap
    (φ : NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete) ⟶
      NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj N) ⋙ discrete)) (a : M) : N :=
  nerveSingleObjEdgeEquiv N (nerveSimplexMap φ 1 ((nerveSingleObjEdgeEquiv M).symm a))

/-- A map between the nerves of two monoids is multiplicative on elements: it sends the
triangle of a product to a triangle. -/
theorem nerveElementMap_mul
    (φ : NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete) ⟶
      NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj N) ⋙ discrete)) (a b : M) :
    nerveElementMap φ (b * a) = nerveElementMap φ b * nerveElementMap φ a := by
  let τ : (nerve (SingleObj M)) _⦋2⦌ :=
    ComposableArrows.mk₂ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M)
      (X₂ := SingleObj.star M) a b
  have h := GroupNerve.elt_δ_one (nerveSimplexMap φ 2 τ)
  have n : ∀ i : Fin 3, (nerve (SingleObj N)).δ i (nerveSimplexMap φ 2 τ) =
      nerveSimplexMap φ 1 ((nerve (SingleObj M)).δ i τ) :=
    fun i => (nerveSimplexMap_map φ (SimplexCategory.δ i) τ).symm
  rw [n 0, n 1, n 2, nerve.δ₀_mk₂_eq, nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq] at h
  exact h

/-- Monoids whose nerves are isomorphic, as 1-uple simplicial spaces with discrete levels, are
isomorphic: the delooping of a monoid remembers its product. -/
def mulEquivOfNerveIso
    (e : NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete) ≅
      NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj N) ⋙ discrete)) : M ≃* N where
  toFun := nerveElementMap e.hom
  invFun := nerveElementMap e.inv
  left_inv a := by
    have h := congrArg (fun t => (t.app (op fun _ => ⦋1⦌)).app (op ⦋0⦌)
      ((nerveSingleObjEdgeEquiv M).symm a)) e.hom_inv_id
    show nerveSingleObjEdgeEquiv M (nerveSimplexMap e.inv 1 ((nerveSingleObjEdgeEquiv N).symm
      (nerveSingleObjEdgeEquiv N (nerveSimplexMap e.hom 1
        ((nerveSingleObjEdgeEquiv M).symm a))))) = a
    rw [Equiv.symm_apply_apply]
    exact (congrArg (nerveSingleObjEdgeEquiv M) h).trans (Equiv.apply_symm_apply _ a)
  right_inv b := by
    have h := congrArg (fun t => (t.app (op fun _ => ⦋1⦌)).app (op ⦋0⦌)
      ((nerveSingleObjEdgeEquiv N).symm b)) e.inv_hom_id
    show nerveSingleObjEdgeEquiv N (nerveSimplexMap e.hom 1 ((nerveSingleObjEdgeEquiv M).symm
      (nerveSingleObjEdgeEquiv M (nerveSimplexMap e.inv 1
        ((nerveSingleObjEdgeEquiv N).symm b))))) = b
    rw [Equiv.symm_apply_apply]
    exact (congrArg (nerveSingleObjEdgeEquiv N) h).trans (Equiv.apply_symm_apply _ b)
  map_mul' a b := nerveElementMap_mul e.hom b a

end MonoidIso

/-- No multiplicative bijection takes the addition modulo 2 to the multiplication modulo 2. -/
theorem isEmpty_mulEquiv_zmod_two : IsEmpty (Multiplicative (ZMod 2) ≃* ZMod 2) := by
  refine ⟨fun ψ => ?_⟩
  have h1 : ∀ x : Multiplicative (ZMod 2), x * x = 1 := by decide
  have h2 := ψ.map_mul (ψ.symm 0) (ψ.symm 0)
  rw [h1, map_one, MulEquiv.apply_symm_apply, mul_zero] at h2
  exact one_ne_zero h2

/-- A k-tuply monoidal structure is extra structure, not a property: the set with two elements
carries two 1-tuply monoidal structures, the addition and the multiplication modulo 2, whose
deloopings are not isomorphic. -/
theorem exists_kTuplyMonoidalStructure_isEmpty_iso :
    ∃ S T : KTuplyMonoidalStructure 1 (NUpleSimplicialSpace.const 0 (discrete.obj (ZMod 2))),
      IsEmpty (S.delooping ≅ T.delooping) :=
  ⟨KTuplyMonoidalStructure.ofMonoid (Multiplicative (ZMod 2)),
    KTuplyMonoidalStructure.ofMonoid (ZMod 2),
    ⟨fun e => isEmpty_mulEquiv_zmod_two.false (mulEquivOfNerveIso e)⟩⟩

/-! ### Braided, and not symmetric -/

/-- The multi-index `(p, q, 0)`. -/
abbrev pqIndex (p q : ℕ) : Fin (2 + 1) → SimplexCategory :=
  fun i => if i = 0 then ⦋p⦌ else if i = 1 then ⦋q⦌ else ⦋0⦌

/-- The morphism of multi-indices `(p, q, 0)` given by two monotone maps. -/
def pqHom {p q p' q' : ℕ} (f : (⦋p⦌ : SimplexCategory) ⟶ ⦋p'⦌)
    (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋q'⦌) : pqIndex p q ⟶ pqIndex p' q' :=
  fun i => match i with
    | 0 => f
    | 1 => g
    | 2 => 𝟙 _

theorem pqHom_comp {p q p' q' p'' q'' : ℕ} (f : (⦋p⦌ : SimplexCategory) ⟶ ⦋p'⦌)
    (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋q'⦌) (f' : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p''⦌)
    (g' : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q''⦌) :
    pqHom f g ≫ pqHom f' g' = pqHom (f ≫ f') (g ≫ g') := by
  funext i
  fin_cases i <;> rfl

variable (X : NUpleSimplicialSpace.{u} (2 + 1))

/-- The space of `(p, q)`-grids of 2-cells of a delooping with two collapsed directions. -/
abbrev pqSpace (p q : ℕ) : SSet.{u} := X.obj (op (pqIndex p q))

/-- The map of grids given by two monotone maps. -/
abbrev pqMap {p q p' q' : ℕ} (f : (⦋p⦌ : SimplexCategory) ⟶ ⦋p'⦌)
    (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋q'⦌) : pqSpace X p' q' ⟶ pqSpace X p q :=
  X.map (pqHom f g).op

/-- The `i`-th interval of `⦋2⦌`. -/
abbrev step (i : Fin 2) : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
  SimplexCategory.subinterval (n := 2) i 1 (by omega)

/-- The long edge of `⦋2⦌`, along which two cells are composed. -/
abbrev long : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ := SimplexCategory.δ 1

/-- The unit cell on an object of the delooping. -/
def unitGrid (b : X.Obj) : pqSpace X 1 1 _⦋0⦌ := (X.map (toZero _).op).app _ b

/-- An edge of `K` is degenerate. -/
def IsDegenerateEdge {K : SSet.{u}} (e : K _⦋1⦌) : Prop := ∃ v : K _⦋0⦌, K.σ 0 v = e

/-- A loop of four edges of `K` contracts: two triangles compose the first two and the last two
edges, and a third composes the results to a degenerate edge. -/
def IsContractibleLoop {K : SSet.{u}} (e : Fin 4 → K _⦋1⦌) : Prop :=
  ∃ s t w : K _⦋2⦌, K.δ 2 s = e 0 ∧ K.δ 0 s = e 1 ∧ K.δ 2 t = e 2 ∧ K.δ 0 t = e 3 ∧
    K.δ 2 w = K.δ 1 s ∧ K.δ 0 w = K.δ 1 t ∧ IsDegenerateEdge (K.δ 1 w)

/-- The Eckmann–Hilton argument for two 2-cells `a` and `a'` of a delooping, run round twice.
Four grids hold `a` and `a'` at two opposite corners and units at the others. Composed in the
first direction, the grids `0`, `1` and `2`, `3` have equal columns, and are joined by paths
with constant columns; composed in the second direction, the grids `1`, `2` and `3`, `0` have
equal rows, and are joined likewise. -/
structure EckmannHiltonLoop (b : X.Obj) (a a' : pqSpace X 1 1 _⦋0⦌) where
  grid : Fin 4 → pqSpace X 2 2 _⦋0⦌
  cells : ∀ (r : Fin 4) (i j : Fin 2), (pqMap X (step i) (step j)).app _ (grid r) =
    ![![![a, unitGrid X b], ![unitGrid X b, a']], ![![unitGrid X b, a'], ![a, unitGrid X b]],
      ![![a', unitGrid X b], ![unitGrid X b, a]], ![![unitGrid X b, a], ![a', unitGrid X b]]] r i j
  first₀ : (pqSpace X 1 2).Edge ((pqMap X long (𝟙 _)).app _ (grid 0))
    ((pqMap X long (𝟙 _)).app _ (grid 1))
  second₁ : (pqSpace X 2 1).Edge ((pqMap X (𝟙 _) long).app _ (grid 1))
    ((pqMap X (𝟙 _) long).app _ (grid 2))
  first₂ : (pqSpace X 1 2).Edge ((pqMap X long (𝟙 _)).app _ (grid 2))
    ((pqMap X long (𝟙 _)).app _ (grid 3))
  second₃ : (pqSpace X 2 1).Edge ((pqMap X (𝟙 _) long).app _ (grid 3))
    ((pqMap X (𝟙 _) long).app _ (grid 0))
  columns : ∀ j : Fin 2, IsDegenerateEdge ((pqMap X (𝟙 _) (step j)).app _ first₀.edge) ∧
    IsDegenerateEdge ((pqMap X (𝟙 _) (step j)).app _ first₂.edge)
  rows : ∀ i : Fin 2, IsDegenerateEdge ((pqMap X (step i) (𝟙 _)).app _ second₁.edge) ∧
    IsDegenerateEdge ((pqMap X (step i) (𝟙 _)).app _ second₃.edge)

/-- The loop of composed cells: it runs from `a` times `a'` to `a'` times `a` and back. -/
def EckmannHiltonLoop.loop {X : NUpleSimplicialSpace.{u} (2 + 1)} {b : X.Obj}
    {a a' : pqSpace X 1 1 _⦋0⦌} (L : EckmannHiltonLoop X b a a') :
    Fin 4 → pqSpace X 1 1 _⦋1⦌ :=
  ![(pqMap X (𝟙 _) long).app _ L.first₀.edge, (pqMap X long (𝟙 _)).app _ L.second₁.edge,
    (pqMap X (𝟙 _) long).app _ L.first₂.edge, (pqMap X long (𝟙 _)).app _ L.second₃.edge]

/-- The braiding of a 2-tuply monoidal 1-category is symmetric when every loop of the
Eckmann–Hilton argument run round twice contracts. -/
def KTuplyMonoidalStructure.IsSymmetricBraiding {D : NUpleSimplicialSpace.{u} 1}
    (S : KTuplyMonoidalStructure 2 D) : Prop :=
  ∀ (b : S.delooping.Obj) (a a' : pqSpace S.delooping 1 1 _⦋0⦌)
    (L : EckmannHiltonLoop S.delooping b a a'), IsContractibleLoop L.loop

/-- When the delooping has discrete levels, as for the ordered commutative monoids, the braiding
is symmetric. -/
theorem KTuplyMonoidalStructure.isSymmetricBraiding_of_discrete {D : NUpleSimplicialSpace.{u} 1}
    (S : KTuplyMonoidalStructure 2 D) {F : (Fin (2 + 1) → SimplexCategory)ᵒᵖ ⥤ Type u}
    (hF : S.delooping = F ⋙ discrete) : S.IsSymmetricBraiding := by
  obtain ⟨X, hX, e⟩ := S
  subst hF
  intro b a a' L
  have h : ∀ r : Fin 4, L.loop r =
      (pqMap (F ⋙ discrete) long long).app (op ⦋0⦌) (L.grid 0) := by
    have e0 := L.first₀.src_eq
    have e0' := L.first₀.tgt_eq
    have e1 := L.second₁.src_eq
    have e1' := L.second₁.tgt_eq
    have e2 := L.first₂.src_eq
    have e2' := L.first₂.tgt_eq
    have e3 := L.second₃.src_eq
    have e3' := L.second₃.tgt_eq
    have hP : ∀ x : F.obj (op (pqIndex 2 2)), F.map (pqHom (𝟙 _) long).op
        (F.map (pqHom long (𝟙 _)).op x) = F.map (pqHom long long).op x := fun x => by
      rw [← Functor.map_comp_apply, ← op_comp, pqHom_comp, Category.id_comp, Category.comp_id]
    have hQ : ∀ x : F.obj (op (pqIndex 2 2)), F.map (pqHom long (𝟙 _)).op
        (F.map (pqHom (𝟙 _) long).op x) = F.map (pqHom long long).op x := fun x => by
      rw [← Functor.map_comp_apply, ← op_comp, pqHom_comp, Category.id_comp, Category.comp_id]
    have h0 : L.loop 0 = F.map (pqHom long long).op (L.grid 0) :=
      (congrArg _ e0).trans (hP _)
    have h01 : L.loop 0 = F.map (pqHom long long).op (L.grid 1) :=
      (congrArg _ e0').trans (hP _)
    have h1 : L.loop 1 = F.map (pqHom long long).op (L.grid 1) :=
      (congrArg _ e1).trans (hQ _)
    have h12 : L.loop 1 = F.map (pqHom long long).op (L.grid 2) :=
      (congrArg _ e1').trans (hQ _)
    have h2 : L.loop 2 = F.map (pqHom long long).op (L.grid 2) :=
      (congrArg _ e2).trans (hP _)
    have h3 : L.loop 3 = F.map (pqHom long long).op (L.grid 0) :=
      (congrArg _ e3').trans (hQ _)
    intro r
    fin_cases r
    exacts [h0, h1.trans (h01.symm.trans h0),
      h2.trans (h12.symm.trans (h1.trans (h01.symm.trans h0))), h3]
  refine ⟨L.loop 0, L.loop 0, L.loop 0, rfl, ?_, ?_, ?_, rfl, rfl, L.loop 0, rfl⟩
  · show L.loop 0 = L.loop 1
    rw [h, h]
  · show L.loop 0 = L.loop 2
    rw [h, h]
  · show L.loop 0 = L.loop 3
    rw [h, h]

/-- With discrete levels: the ordered commutative monoids are symmetric monoidal. -/
theorem isSymmetricBraiding_ofOrdered (P : Type u) [AddCommMonoid P] [PartialOrder P]
    [IsOrderedAddMonoid P] : (KTuplyMonoidalStructure.ofOrdered 2 P).IsSymmetricBraiding :=
  KTuplyMonoidalStructure.isSymmetricBraiding_of_discrete _
    (F := (splitLast 2).op ⋙ orderedBarSet 2 P) rfl

section Bicharacter

open Bicharacter

/-- The categorical group of a bicharacter `c` of `A` with values in `B`, with objects `A` and
automorphisms `B`, as a 2-tuply monoidal 1-category: a braided monoidal category. -/
def KTuplyMonoidalStructure.ofBicharacter {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (c : A →+ A →+ B) :
    KTuplyMonoidalStructure 2 ((shiftIndexFunctor 2 1).op ⋙ Bicharacter.delooping c) where
  delooping := Bicharacter.delooping c
  isKMonoidal := isKMonoidal_delooping
  shiftIso := Iso.refl _

/-- The spaces of grids of the delooping of a bicharacter act on vertices as the groupoids of
configurations. -/
theorem pqMap_delooping_vertex {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (c : A →+ A →+ B) {p q p' q' : ℕ} (f : (⦋p⦌ : SimplexCategory) ⟶ ⦋p'⦌)
    (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋q'⦌) (z : Config c (Fin (p' + 1)) (Fin (q' + 1))) :
    (pqMap (Bicharacter.delooping c) f g).app (op ⦋0⦌) (nerveEquiv.symm z) =
      nerveEquiv.symm ((Config.restrict f.toOrderHom g.toOrderHom).obj z) :=
  ComposableArrows.ext₀ rfl

/-- The spaces of grids of the delooping of a bicharacter act on edges as the groupoids of
configurations. -/
theorem edgeValue_pqMap_delooping {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (c : A →+ A →+ B) {p q p' q' : ℕ} (f : (⦋p⦌ : SimplexCategory) ⟶ ⦋p'⦌)
    (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋q'⦌)
    (e : (nerve (Config c (Fin (p' + 1)) (Fin (q' + 1)))) _⦋1⦌) :
    edgeValue (P := Fin (p + 1)) (Q := Fin (q + 1))
        ((pqMap (Bicharacter.delooping c) f g).app (op ⦋1⦌) e) =
      fun i i' j j' => edgeValue e (f.toOrderHom i) (f.toOrderHom i') (g.toOrderHom j)
        (g.toOrderHom j') :=
  rfl

/-- An edge of a space of grids of the delooping of a bicharacter from an arrow. -/
def pqEdge {A B : Type u} [AddCommGroup A] [AddCommGroup B] {c : A →+ A →+ B} {p q : ℕ}
    {s t : Config c (Fin (p + 1)) (Fin (q + 1))} (k : s ⟶ t)
    {x y : pqSpace (Bicharacter.delooping c) p q _⦋0⦌} (hx : nerveEquiv.symm s = x)
    (hy : nerveEquiv.symm t = y) : (pqSpace (Bicharacter.delooping c) p q).Edge x y :=
  SSet.Edge.mk (ComposableArrows.mk₁ k)
    (Eq.trans (b := nerveEquiv.symm s) (ComposableArrows.ext₀ rfl) hx)
    (Eq.trans (b := nerveEquiv.symm t) (ComposableArrows.ext₀ rfl) hy)

theorem edgeValue_pqEdge {A B : Type u} [AddCommGroup A] [AddCommGroup B] {c : A →+ A →+ B}
    {p q : ℕ} {s t : Config c (Fin (p + 1)) (Fin (q + 1))} (k : s ⟶ t)
    {x y : pqSpace (Bicharacter.delooping c) p q _⦋0⦌} (hx : nerveEquiv.symm s = x)
    (hy : nerveEquiv.symm t = y) :
    edgeValue (P := Fin (p + 1)) (Q := Fin (q + 1)) (pqEdge k hx hy).edge = k.1 :=
  rfl

/-- An arrow on which the function of pairs vanishes gives edges on which it vanishes after
every restriction. -/
theorem edgeValue_pqMap_pqEdge_eq_zero {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {c : A →+ A →+ B} {p q p' q' : ℕ} (f : (⦋p⦌ : SimplexCategory) ⟶ ⦋p'⦌)
    (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋q'⦌) {s t : Config c (Fin (p' + 1)) (Fin (q' + 1))}
    (k : s ⟶ t) (hk : k.1 = 0) {x y : pqSpace (Bicharacter.delooping c) p' q' _⦋0⦌}
    (hx : nerveEquiv.symm s = x) (hy : nerveEquiv.symm t = y) :
    edgeValue (P := Fin (p + 1)) (Q := Fin (q + 1))
      ((pqMap (Bicharacter.delooping c) f g).app (op ⦋1⦌) (pqEdge k hx hy).edge) = 0 := by
  rw [edgeValue_pqMap_delooping c f g (pqEdge k hx hy).edge]
  funext i i' j j'
  rw [show edgeValue (P := Fin (p' + 1)) (Q := Fin (q' + 1)) (pqEdge k hx hy).edge = k.1 from rfl,
    hk]
  rfl

/-- A path of a space of grids on which the function of pairs vanishes is degenerate. -/
theorem isDegenerateEdge_pqSpace {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {c : A →+ A →+ B} {p q : ℕ} (e : pqSpace (Bicharacter.delooping c) p q _⦋1⦌)
    (h : edgeValue (P := Fin (p + 1)) (Q := Fin (q + 1)) e = 0) : IsDegenerateEdge e :=
  exists_σ_eq_of_edgeValue_eq_zero _ h

/-- The value of the third side of a triangle of grids is the sum of the values of the others. -/
theorem edgeValue_pq_δ_one {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {c : A →+ A →+ B} {p q : ℕ} (s : pqSpace (Bicharacter.delooping c) p q _⦋2⦌) :
    edgeValue (P := Fin (p + 1)) (Q := Fin (q + 1))
        ((pqSpace (Bicharacter.delooping c) p q).δ 1 s) =
      edgeValue (P := Fin (p + 1)) (Q := Fin (q + 1))
          ((pqSpace (Bicharacter.delooping c) p q).δ 2 s) +
        edgeValue (P := Fin (p + 1)) (Q := Fin (q + 1))
          ((pqSpace (Bicharacter.delooping c) p q).δ 0 s) :=
  edgeValue_δ_one s

theorem edgeValue_pq_σ {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {c : A →+ A →+ B} {p q : ℕ} (v : pqSpace (Bicharacter.delooping c) p q _⦋0⦌) :
    edgeValue (P := Fin (p + 1)) (Q := Fin (q + 1))
      ((pqSpace (Bicharacter.delooping c) p q).σ 0 v) = 0 :=
  edgeValue_σ v

/-- The integers with the braiding by multiplication: the two braidings of `1` with itself
compose to `-2`, so this braided monoidal category is not symmetric. -/
theorem not_isSymmetricBraiding_ofBicharacter_intMul :
    ¬ (KTuplyMonoidalStructure.ofBicharacter intMul).IsSymmetricBraiding := by
  let X := Bicharacter.delooping intMul
  let o : X.Obj := nerveEquiv.symm
    (⟨fun _ _ => 1, fun _ _ _ => mul_one 1, fun _ _ _ => rfl⟩ : Config intMul (Fin 1) (Fin 1))
  let a : pqSpace X 1 1 _⦋0⦌ := nerveEquiv.symm oneCell
  let first : (pqSpace X 1 2).Edge ((pqMap X long (𝟙 _)).app _ (nerveEquiv.symm (stepGrid 0 1)))
      ((pqMap X long (𝟙 _)).app _ (nerveEquiv.symm (stepGrid 1 0))) :=
    pqEdge exchangeHom (pqMap_delooping_vertex intMul long (𝟙 _) (stepGrid 0 1)).symm
      (pqMap_delooping_vertex intMul long (𝟙 _) (stepGrid 1 0)).symm
  let second : (pqSpace X 2 1).Edge
      ((pqMap X (𝟙 _) long).app _ (nerveEquiv.symm (stepGrid 1 0)))
      ((pqMap X (𝟙 _) long).app _ (nerveEquiv.symm (stepGrid 0 1))) :=
    pqEdge (eqToHom restrict_stepGrid_swap)
      (pqMap_delooping_vertex intMul (𝟙 _) long (stepGrid 1 0)).symm
      (pqMap_delooping_vertex intMul (𝟙 _) long (stepGrid 0 1)).symm
  have hfirst : ∀ {p q : ℕ} (f : (⦋p⦌ : SimplexCategory) ⟶ ⦋1⦌) (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋2⦌),
      edgeValue (P := Fin (p + 1)) (Q := Fin (q + 1)) ((pqMap X f g).app _ first.edge) =
        fun i i' j j' => exchangeHom.1 (f.toOrderHom i) (f.toOrderHom i') (g.toOrderHom j)
          (g.toOrderHom j') := fun f g => edgeValue_pqMap_delooping intMul f g first.edge
  have hsecond : ∀ {p q : ℕ} (f : (⦋p⦌ : SimplexCategory) ⟶ ⦋2⦌) (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋1⦌),
      edgeValue (P := Fin (p + 1)) (Q := Fin (q + 1)) ((pqMap X f g).app _ second.edge) = 0 :=
    fun f g => edgeValue_pqMap_pqEdge_eq_zero f g _ (Config.eqToHom_val restrict_stepGrid_swap) _ _
  have hcell : ∀ i i' p q : Fin 2,
      (pqMap X (step p) (step q)).app (op ⦋0⦌) (nerveEquiv.symm (stepGrid i i')) =
        if (p = 0 ∧ q = i) ∨ (p = 1 ∧ q = i') then a else unitGrid X o := fun i i' p q => by
    rw [pqMap_delooping_vertex, restrict_stepGrid]
    split_ifs
    · rfl
    · exact ComposableArrows.ext₀ (Config.ext rfl)
  intro hS
  let L : EckmannHiltonLoop X o a a :=
    { grid := ![nerveEquiv.symm (stepGrid 0 1), nerveEquiv.symm (stepGrid 1 0),
        nerveEquiv.symm (stepGrid 0 1), nerveEquiv.symm (stepGrid 1 0)]
      cells := fun r i j => by
        fin_cases r <;> fin_cases i <;> fin_cases j <;> exact hcell _ _ _ _
      first₀ := first
      second₁ := second
      first₂ := first
      second₃ := second
      columns := fun j => by
        have h : IsDegenerateEdge ((pqMap X (𝟙 _) (step j)).app _ first.edge) :=
          isDegenerateEdge_pqSpace _ ((hfirst _ _).trans
            (funext fun p => funext fun q => funext fun i => funext fun i' =>
              exchangeHom_step j _ _ i i'))
        exact ⟨h, h⟩
      rows := fun i => by
        have h : IsDegenerateEdge ((pqMap X (step i) (𝟙 _)).app _ second.edge) :=
          isDegenerateEdge_pqSpace _ (hsecond _ _)
        exact ⟨h, h⟩ }
  obtain ⟨s, t, w, hs, hs', ht, ht', hw, hw', v, hv⟩ := hS o a a L
  let ev : pqSpace X 1 1 _⦋1⦌ → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℤ :=
    edgeValue (P := Fin (1 + 1)) (Q := Fin (1 + 1))
  have e : ev (L.loop 0) + ev (L.loop 1) + (ev (L.loop 2) + ev (L.loop 3)) = 0 := by
    have e₁ : ev (L.loop 0) + ev (L.loop 1) = ev ((pqSpace X 1 1).δ 1 s) :=
      (congrArg₂ (fun x y => ev x + ev y) hs hs').symm.trans (edgeValue_pq_δ_one s).symm
    have e₂ : ev (L.loop 2) + ev (L.loop 3) = ev ((pqSpace X 1 1).δ 1 t) :=
      (congrArg₂ (fun x y => ev x + ev y) ht ht').symm.trans (edgeValue_pq_δ_one t).symm
    rw [e₁, e₂]
    exact (congrArg₂ (fun x y => ev x + ev y) hw hw').symm.trans
      ((edgeValue_pq_δ_one w).symm.trans ((congrArg ev hv).symm.trans (edgeValue_pq_σ v)))
  have h := congrFun (congrFun (congrFun (congrFun e (0 : Fin 2)) (1 : Fin 2)) (0 : Fin 2))
    (1 : Fin 2)
  have h₁ : edgeValue (L.loop 1) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) = 0 :=
    congrFun (congrFun (congrFun (congrFun (hsecond long (𝟙 _)) _) _) _) _
  have h₀ : edgeValue (L.loop 0) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) = -1 :=
    (congrFun (congrFun (congrFun (congrFun (hfirst (𝟙 _) long) _) _) _) _).trans exchangeHom_long
  change edgeValue (L.loop 0) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) +
    edgeValue (L.loop 1) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) +
    (edgeValue (L.loop 0) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) +
    edgeValue (L.loop 1) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2)) = 0 at h
  rw [h₀, h₁] at h
  norm_num at h

end Bicharacter

/-! ### Two monoidal products commute -/

/-- **Eckmann–Hilton**, the converse of `ofAddCommMonoid`: if a 2-tuply monoidal 0-category has a
delooping with discrete levels whose first direction, over the edge in the second, is the nerve
of a monoid `M`, then `M` is commutative. -/
theorem KTuplyMonoidalStructure.mul_comm_of_iso_nerve {M : Type u} [Monoid M]
    {D : NUpleSimplicialSpace.{u} 0} (S : KTuplyMonoidalStructure 2 D)
    {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u} (hF : S.delooping = F ⋙ discrete)
    (φ : (sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ F ≅ nerve (SingleObj M)) (g g' : M) :
    g * g' = g' * g :=
  mul_comm_of_isNUpleSegal_discrete (hF ▸ S.isKMonoidal.1.1.1) (fun i x hlt hi => by
    have e : (freezeFunctor i fun _ => ⦋1⦌).obj x = x := by
      funext j
      rw [freezeFunctor_obj_apply]
      split_ifs with h1 h2
      · exact (hlt j h1).symm
      · exact h2 ▸ hi.symm
      · rfl
    have h : IsKMonoidal 2 0 (F ⋙ discrete : NUpleSimplicialSpace.{u} (2 + 0)) := hF ▸ S.isKMonoidal
    have hw := IsKMonoidal.isWeakEquivalence_toUnit_freeze h le_rfl i (by omega) x
    rwa [e] at hw) φ g g'

/-- The permutations of three letters are 1-tuply monoidal by their composition, and no 2-tuply
monoidal structure with discrete levels has their composition as a product. -/
theorem not_exists_kTuplyMonoidalStructure_two_perm :
    Nonempty (KTuplyMonoidalStructure 1
        (NUpleSimplicialSpace.const 0 (discrete.obj (Equiv.Perm (Fin 3))))) ∧
      ∀ (D : NUpleSimplicialSpace.{0} 0) (S : KTuplyMonoidalStructure 2 D)
        (F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type), S.delooping = F ⋙ discrete →
          IsEmpty ((sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ F ≅
            nerve (SingleObj (Equiv.Perm (Fin 3)))) :=
  ⟨⟨KTuplyMonoidalStructure.ofMonoid _⟩, fun _ S _ hF =>
    ⟨fun φ => absurd (congrArg (fun e : Equiv.Perm (Fin 3) => e 0)
      (S.mul_comm_of_iso_nerve hF φ (Equiv.swap 0 1) (Equiv.swap 1 2))) (by decide)⟩⟩

end HigherCat
