import Canon.HigherCat.Extension
import Canon.HigherCat.Truncation
import Canon.HigherCat.NUple.Sanity
import Canon.HigherCat.NFold.Sanity
import Canon.HigherCat.ArrowSpace.Sanity
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Tests of the extension of n-uple simplicial spaces

The extension is tested on its levels, which do not depend on the last index, on its structure
maps in the last direction, which are identities, and on its values: a constant diagram stays
constant, and the interval put in one direction goes to the interval put in the same direction,
which is then not the last one. The interval put in the new last direction is not an extension
of any diagram.

The extension is left adjoint to the truncation of `Canon.HigherCat.Truncation`, and the unit of
the adjunction is an identity: truncating the extension of a diagram gives the diagram back. So
the extension functor is fully faithful.

The extension keeps the conditions of higher categories: the extension of a complete n-fold
Segal space is a complete (n+1)-fold Segal space. A Kan complex extended to a simplicial space
has the paths as its arrows.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### Levels, slices and values -/

section Extension

variable {n : ℕ}

/-- On a diagram the extension functor is the extension by a constant last direction. -/
theorem extensionFunctor_obj_eq_extension (X : NUpleSimplicialSpace.{u} n) :
    (extensionFunctor n).obj X = X.extension :=
  rfl

/-- The level of the extension at a multi-index `(k_1, …, k_n, k)` is the level of the diagram
at `(k_1, …, k_n)`. -/
theorem extensionFunctor_obj_obj (X : NUpleSimplicialSpace.{u} n)
    (k : Fin (n + 1) → SimplexCategory) :
    ((extensionFunctor n).obj X).obj (op k) = X.obj (op (Fin.init k)) :=
  rfl

/-- The levels of the extension do not depend on the last index. -/
theorem extensionFunctor_obj_obj_snoc (X : NUpleSimplicialSpace.{u} n)
    (l : Fin n → SimplexCategory) (a : SimplexCategory) :
    ((extensionFunctor n).obj X).obj (op (Fin.snoc l a)) = X.obj (op l) :=
  congrArg (fun t => X.obj (op t)) (Fin.init_snoc (α := fun _ => SimplexCategory) a l)

/-- A map of diagrams is extended by the same maps of levels. -/
theorem extensionFunctor_map_app_initFunctor {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y)
    (k : Fin (n + 1) → SimplexCategory) :
    ((extensionFunctor n).map f).app (op k) = f.app (op (Fin.init k)) :=
  rfl

/-- The extension is constant in the last direction: its slice in the last direction, at any
multi-index, is the constant simplicial space on a level of the diagram, so that all its maps
in the last direction are identities. -/
theorem extensionFunctor_obj_slice_last (X : NUpleSimplicialSpace.{u} n)
    (k : Fin (n + 1) → SimplexCategory) :
    ((extensionFunctor n).obj X).slice (Fin.last n) k =
      (Functor.const SimplexCategoryᵒᵖ).obj (X.obj (op (Fin.init k))) := by
  have h : sliceFunctor (Fin.last n) k ⋙ initFunctor n =
      (Functor.const SimplexCategory).obj (Fin.init k) := by
    refine Functor.pi_ext _ _ fun j => ?_
    exact (if_neg (Fin.castSucc_lt_last j).ne :
      (if j.castSucc = Fin.last n then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj (k j.castSucc)) = _)
  have h' : ((extensionFunctor n).obj X).slice (Fin.last n) k =
      ((Functor.const SimplexCategory).obj (Fin.init k)).op ⋙ X :=
    congrArg (fun F : SimplexCategory ⥤ (Fin n → SimplexCategory) => F.op ⋙ X) h
  rw [h']
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  simp

/-- In the directions before the last the slices of the extension are those of the diagram. -/
theorem extensionFunctor_obj_slice_castSucc (X : NUpleSimplicialSpace.{u} n) (i : Fin n)
    (k : Fin (n + 1) → SimplexCategory) :
    ((extensionFunctor n).obj X).slice i.castSucc k = X.slice i (Fin.init k) := by
  have h : sliceFunctor i.castSucc k ⋙ initFunctor n = sliceFunctor i (Fin.init k) := by
    refine Functor.pi_ext _ _ fun j => ?_
    by_cases hji : j = i
    · subst hji
      exact (if_pos rfl : (if j.castSucc = j.castSucc then 𝟭 SimplexCategory else _) = _).trans
        (if_pos rfl : (if j = j then 𝟭 SimplexCategory else _) = _).symm
    · exact (if_neg fun h => hji (Fin.castSucc_injective _ h) :
        (if j.castSucc = i.castSucc then 𝟭 SimplexCategory
          else (Functor.const SimplexCategory).obj (k j.castSucc)) = _).trans
        (if_neg hji : (if j = i then 𝟭 SimplexCategory else _) = _).symm
  exact congrArg (fun F : SimplexCategory ⥤ (Fin n → SimplexCategory) => F.op ⋙ X) h

/-- The extension of a constant diagram is constant. -/
theorem extensionFunctor_obj_const (K : SSet.{u}) :
    (extensionFunctor n).obj (const n K) = const (n + 1) K :=
  rfl

/-- The extension of the interval put in a direction is the interval put in the same direction,
which is then not the last one. -/
theorem extensionFunctor_obj_intervalInDirection (i : Fin n) :
    (extensionFunctor n).obj (intervalInDirection.{u} i) = intervalInDirection i.castSucc :=
  rfl

/-- The extension of the interval put in a direction has two vertices in the level `(0, …, 0)`
and three in the level `(1, …, 1)`, as the interval has: it is not constant. -/
theorem card_extensionFunctor_obj_intervalInDirection (i : Fin n) :
    Nat.card ((((extensionFunctor n).obj (intervalInDirection.{u} i)).obj
      (op fun _ => ⦋0⦌)) _⦋0⦌) = 2 ∧
    Nat.card ((((extensionFunctor n).obj (intervalInDirection.{u} i)).obj
      (op fun _ => ⦋1⦌)) _⦋0⦌) = 3 :=
  card_levels_intervalInDirection i

/-- The extension of the interval put in the only direction varies with the first index and
not with the new last one: its level `(1, 0)` has three vertices, the edges of the interval, and
its level `(0, 1)` has two, the end points. -/
theorem card_extensionFunctor_obj_intervalInDirection_zero :
    Nat.card ((((extensionFunctor 1).obj (intervalInDirection.{u} 0)).obj
      (op ![⦋1⦌, ⦋0⦌])) _⦋0⦌) = 3 ∧
    Nat.card ((((extensionFunctor 1).obj (intervalInDirection.{u} 0)).obj
      (op ![⦋0⦌, ⦋1⦌])) _⦋0⦌) = 2 := by
  refine ⟨card_interval_edges, ?_⟩
  change Nat.card ((Δ[1] : SSet.{u}) _⦋0⦌) = 2
  rw [Nat.card_congr SSet.stdSimplex.obj₀Equiv, Nat.card_fin]

/-- The interval put in the last direction is not the extension of a diagram, even up to
isomorphism: its levels `(1, …, 1, 0)` and `(1, …, 1, 1)` have two and three vertices, whereas
the levels of an extension do not depend on the last index. -/
theorem isEmpty_extensionFunctor_obj_iso_intervalInDirection_last
    (Y : NUpleSimplicialSpace.{u} n) :
    IsEmpty ((extensionFunctor n).obj Y ≅ intervalInDirection.{u} (Fin.last n)) := by
  refine ⟨fun e => ?_⟩
  have key : ∀ (k : Fin (n + 1) → SimplexCategory) (a : SimplexCategory),
      k (Fin.last n) = a →
      Nat.card ((Y.obj (op (Fin.init k))) _⦋0⦌) = Nat.card ((Δ[1] : SSet.{u}).obj (op a)) := by
    intro k a ha
    subst ha
    exact Nat.card_congr ((e.app (op k)).app (op ⦋0⦌)).toEquiv
  have h₀ := key (Fin.snoc (fun _ => ⦋1⦌) ⦋0⦌) ⦋0⦌
    (Fin.snoc_last (α := fun _ => SimplexCategory) _ _)
  have h₁ := key (fun _ => ⦋1⦌) ⦋1⦌ rfl
  rw [Fin.init_snoc] at h₀
  have h₂ : Nat.card ((Δ[1] : SSet.{u}) _⦋0⦌) = Nat.card ((Δ[1] : SSet.{u}) _⦋1⦌) :=
    h₀.symm.trans h₁
  rw [card_interval_edges, Nat.card_congr SSet.stdSimplex.obj₀Equiv, Nat.card_fin] at h₂
  exact absurd h₂ (by decide)

end Extension

/-! ### The adjunction with the truncation -/

section Adjunction

variable {n : ℕ}

/-- In the places before the last the morphism `collapseLast` is an identity. -/
theorem collapseLast_app_castSucc (k : Fin (n + 1) → SimplexCategory) (j : Fin n) :
    (collapseLast n).app k j.castSucc =
      eqToHom (appendZeroFunctor_obj_castSucc n ((initFunctor n).obj k) j).symm := by
  show Fin.lastCases
    (motive := fun j => k j ⟶ (appendZeroFunctor n 1).obj ((initFunctor n).obj k) j)
    _ _ j.castSucc = _
  rw [Fin.lastCases_castSucc]
  rfl

/-- Two morphisms of the simplex category to an object that is `⦋0⦌` are equal. -/
theorem hom_ext_of_eq_zero {a b : SimplexCategory} (hb : b = ⦋0⦌) (f g : a ⟶ b) : f = g := by
  subst hb
  exact Subsingleton.elim _ _

/-- Forgetting the last entry is left adjoint to appending `⦋0⦌`: a morphism from a multi-index
`k` to `(l, 0)` is the same as a morphism from `k` without its last entry to `l`. The unit is
`collapseLast`, and the counit is an identity. -/
def initFunctorAdjunction (n : ℕ) : initFunctor n ⊣ appendZeroFunctor n 1 :=
  Adjunction.mkOfUnitCounit
    { unit := collapseLast n
      counit := eqToHom (appendZeroFunctor_comp_initFunctor n)
      left_triangle := by
        refine NatTrans.ext (funext fun k => funext fun j => ?_)
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
          Functor.whiskerLeft_app, eqToHom_app, Category.id_comp, Pi.comp_apply,
          Functor.eqToHom_proj]
        exact (congrArg (· ≫ _) (collapseLast_app_castSucc k j)).trans
          ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))
      right_triangle := by
        refine NatTrans.ext (funext fun l => funext fun j => ?_)
        refine Fin.lastCases ?_ (fun j => ?_) j
        · exact hom_ext_of_eq_zero (appendZeroFunctor_obj_last n l) _ _
        · simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_inv_app,
            Functor.whiskerLeft_app, eqToHom_app, Category.id_comp, Pi.comp_apply, eqToHom_map,
            Functor.eqToHom_proj]
          exact (congrArg (· ≫ _) (collapseLast_app_castSucc _ j)).trans
            ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl)) }

/-- Extension is left adjoint to truncation: a map from the extension of a diagram `Y` to a
diagram `X` is the same as a map from `Y` to the truncation of `X`. -/
def extensionAdjunction (n : ℕ) : extensionFunctor.{u} n ⊣ truncation.{u} n 1 :=
  (initFunctorAdjunction n).op.whiskerLeft _

/-- Truncation undoes extension: extending a diagram by a constant last direction and
truncating gives the diagram back. -/
theorem truncation_obj_extension (X : NUpleSimplicialSpace.{u} n) :
    (truncation n 1).obj ((extensionFunctor n).obj X) = X := by
  show (appendZeroFunctor n 1 ⋙ initFunctor n).op ⋙ X = X
  rw [appendZeroFunctor_comp_initFunctor]
  rfl

/-- The unit of the adjunction between extension and truncation is an identity. -/
theorem extensionAdjunction_unit_app (X : NUpleSimplicialSpace.{u} n) :
    (extensionAdjunction n).unit.app X = eqToHom (truncation_obj_extension X).symm := by
  ext k : 2
  simp only [Functor.id_obj, Functor.comp_obj, extensionAdjunction, initFunctorAdjunction,
    Adjunction.whiskerLeft_unit_app_app, Functor.op_obj, Adjunction.op_unit,
    Adjunction.mkOfUnitCounit_counit, NatTrans.op_app, eqToHom_app, eqToHom_op, op_unop,
    eqToHom_map]
  rfl

/-- The unit of the adjunction between extension and truncation is an isomorphism. -/
theorem isIso_extensionAdjunction_unit : IsIso (extensionAdjunction.{u} n).unit := by
  have h : ∀ X : NUpleSimplicialSpace.{u} n, IsIso ((extensionAdjunction n).unit.app X) :=
    fun X => by
      rw [extensionAdjunction_unit_app]
      infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The extension functor is fully faithful: the maps between the extensions of two diagrams
are exactly the extensions of the maps between the diagrams. -/
theorem bijective_extensionFunctor_map (X Y : NUpleSimplicialSpace.{u} n) :
    Function.Bijective
      ((extensionFunctor n).map :
        (X ⟶ Y) → ((extensionFunctor n).obj X ⟶ (extensionFunctor n).obj Y)) :=
  haveI := isIso_extensionAdjunction_unit.{u} (n := n)
  (extensionAdjunction n).fullyFaithfulLOfIsIsoUnit.map_bijective X Y

end Adjunction

/-! ### Complete Segal spaces -/

section Segal

variable {n : ℕ}

/-- Forgetting the last entry after freezing a place before the last is freezing the same place
after forgetting the last entry. -/
theorem freezeFunctor_castSucc_comp_initFunctor (i : Fin n)
    (k : Fin (n + 1) → SimplexCategory) :
    freezeFunctor i.castSucc k ⋙ initFunctor n = initFunctor n ⋙ freezeFunctor i (Fin.init k) := by
  refine Functor.pi_ext _ _ fun j => ?_
  show (if j.castSucc < i.castSucc then (Functor.const _).obj (k j.castSucc)
      else if j.castSucc = i.castSucc then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.castSucc) =
    initFunctor n ⋙ (if j < i then (Functor.const _).obj (k j.castSucc)
      else if j = i then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin n => SimplexCategory) j)
  simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
  split_ifs <;> rfl

/-- Forgetting the last entry after freezing the last place gives a constant functor. -/
theorem freezeFunctor_last_comp_initFunctor (k : Fin (n + 1) → SimplexCategory) :
    freezeFunctor (Fin.last n) k ⋙ initFunctor n = (Functor.const _).obj (Fin.init k) := by
  refine Functor.pi_ext _ _ fun j => ?_
  show (if j.castSucc < Fin.last n then (Functor.const _).obj (k j.castSucc)
      else if j.castSucc = Fin.last n then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.castSucc) = _
  rw [if_pos (Fin.castSucc_lt_last j)]
  rfl

/-- Forgetting the last entry of a multi-index with `⦋0⦌` put after a place before the last. -/
theorem init_zeroAfter_castSucc (i : Fin n) (k : Fin (n + 1) → SimplexCategory) :
    Fin.init (zeroAfter i.castSucc k) = zeroAfter i (Fin.init k) := by
  funext j
  show zeroAfter i.castSucc k j.castSucc = zeroAfter i (Fin.init k) j
  by_cases h : i < j
  · rw [zeroAfter_of_lt _ _ h, zeroAfter_of_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 h)]
  · rw [zeroAfter_of_le _ _ (not_lt.1 h),
      zeroAfter_of_le _ _ (Fin.castSucc_le_castSucc_iff.2 (not_lt.1 h))]
    rfl

/-- The extension of an n-uple Segal space whose levels are Kan complexes is an (n+1)-uple Segal
space: its slices in the new last direction are constant simplicial spaces, on the levels. With
at least one direction the levels of an n-uple Segal space are always Kan complexes. -/
theorem isNUpleSegal_extensionFunctor_obj {X : NUpleSimplicialSpace.{u} n}
    (hK : ∀ k : Fin n → SimplexCategory, SSet.KanComplex (X.obj (op k)))
    (h : IsNUpleSegal X) : IsNUpleSegal ((extensionFunctor n).obj X) := fun i k => by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [extensionFunctor_obj_slice_last]
    have := hK (Fin.init k)
    exact isSegalSpace_const _
  · rw [extensionFunctor_obj_slice_castSucc]
    exact h _ _

/-- The extension of an n-fold Segal space whose levels are Kan complexes is an (n+1)-fold
Segal space. -/
theorem isNFoldSegal_extensionFunctor_obj {X : NUpleSimplicialSpace.{u} n}
    (hK : ∀ k : Fin n → SimplexCategory, SSet.KanComplex (X.obj (op k)))
    (h : IsNFoldSegal X) : IsNFoldSegal ((extensionFunctor n).obj X) := by
  refine ⟨isNUpleSegal_extensionFunctor_obj hK h.1, fun i k => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have e : (freezeFunctor (Fin.last n) k).op ⋙ (extensionFunctor n).obj X =
        ((Functor.const (Fin (n + 1) → SimplexCategory)).obj (Fin.init k)).op ⋙ X :=
      congrArg (fun F : (Fin (n + 1) → SimplexCategory) ⥤ (Fin n → SimplexCategory) => F.op ⋙ X)
        (freezeFunctor_last_comp_initFunctor k)
    rw [e]
    intro l
    exact isWeakEquivalence_of_eq_id _ rfl (X.map_id _)
  · have e : (freezeFunctor i.castSucc k).op ⋙ (extensionFunctor n).obj X =
        (initFunctor n).op ⋙ (freezeFunctor i (Fin.init k)).op ⋙ X :=
      congrArg (fun F : (Fin (n + 1) → SimplexCategory) ⥤ (Fin n → SimplexCategory) => F.op ⋙ X)
        (freezeFunctor_castSucc_comp_initFunctor i k)
    rw [e]
    exact (h.2 i (Fin.init k)).comp (initFunctor n)

/-- The extension of a complete n-fold Segal space is a complete (n+1)-fold Segal space: an
`(∞, n)`-category is an `(∞, n+1)`-category whose `(n+1)`-morphisms are all invertible. -/
theorem isCompleteNFoldSegal_extensionFunctor_obj {X : NUpleSimplicialSpace.{u} n}
    (h : IsCompleteNFoldSegal X) : IsCompleteNFoldSegal ((extensionFunctor n).obj X) := by
  refine ⟨isNFoldSegal_extensionFunctor_obj h.2.1 h.1, fun _ => h.2.1 _, fun i k => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [extensionFunctor_obj_slice_last]
    exact (isCompleteSegalSpace_const_iff _).2 (h.2.1 _)
  · rw [extensionFunctor_obj_slice_castSucc, init_zeroAfter_castSucc]
    exact h.2.2 i _

end Segal

/-! ### Kan complexes -/

section Kan

/-- A Kan complex `K`, a diagram without directions, extended to a simplicial space: there is
an arrow from `x` to `y` exactly when `x` and `y` lie in the same path component of `K`, so the
arrows of the extension are the paths. -/
theorem nonempty_obj_homSpace_extensionFunctor_obj_const_iff (K : SSet.{u}) [SSet.KanComplex K]
    (x y : K _⦋0⦌) :
    Nonempty (homSpace (n := 0) ((extensionFunctor 0).obj (const 0 K)) x y).Obj ↔
      SSet.π₀.mk x = SSet.π₀.mk y :=
  nonempty_obj_homSpace_const_iff_π₀_mk_eq 0 K x y

end Kan

end HigherCat
