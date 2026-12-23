import Canon.HigherCat.Truncation
import Canon.HigherCat.Extension.Sanity
import Canon.HigherCat.Hybrid
import Canon.HigherCat.DwyerKan.Sanity
import Canon.Lemmas.HigherCat.MonoidNerve

/-!
# Tests of the truncation of multi-simplicial spaces

The truncation from `k + m` directions to `k` is tested on its levels, which are the levels of
the diagram at the multi-indices followed by `m` entries `0`: discarding no direction does
nothing, discarding `m + 1` directions is discarding the last one and then `m` more, the
interval put in a direction that is kept is kept, and the interval put in a direction that is
discarded is cut down to its two end points.

The truncation by one direction is tested on its structure maps, which are those of the diagram
in the directions before the last, and on its values: a constant diagram is given back.
Truncation undoes extension, on diagrams, by the tests of `Canon.HigherCat.Extension.Sanity`,
and on maps.

The map from the extended truncation is shown to be the counit of the adjunction between
extension and truncation of those tests, whose unit is an identity, so that every map to a
diagram from one that is constant in the last direction factors through it in exactly one way.
It is an isomorphism on the levels whose last index is `0` and for a diagram that is constant in
the last direction. It is not onto in general: for the interval put in the last direction the
edge from `0` to `1` is not in its image.

The truncation keeps the conditions of higher categories: the truncation of a complete
(k+m)-fold Segal space, or of a j-hybrid one, is a complete, or j-hybrid, k-fold Segal space,
and a diagram is a complete n-fold Segal space exactly when its extension is a complete
(n+1)-fold Segal space.

With one direction the truncation of a simplicial space `X` is its zeroth space `X_0`, the map
from its extension is the degeneracy map from `X_0` to `X_1`, and `X` is a complete Segal space
exactly when this map is a weak equivalence onto the invertible arrows. For the nerve of a
monoid the truncation is a point and the map has the identity arrow only in its image.
Truncation does not commute with completion: the truncation of a completion map of the nerve of
a category with two isomorphic objects is no completion.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### The index functor -/

section Index

variable {n : ℕ}

/-- Appending `⦋0⦌` to a multi-index, on multi-indices. -/
theorem appendZeroFunctor_obj (l : Fin n → SimplexCategory) :
    (appendZeroFunctor n 1).obj l = Fin.snoc l ⦋0⦌ := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [appendZeroFunctor_obj_last, Fin.snoc_last]
  · rw [appendZeroFunctor_obj_castSucc, Fin.snoc_castSucc]

/-- With two directions, appending `⦋0⦌` to the multi-index `(3, 5)` gives `(3, 5, 0)`. -/
theorem appendZeroFunctor_len_example :
    ((appendZeroFunctor 2 1).obj ![⦋3⦌, ⦋5⦌] 0).len = 3 ∧
    ((appendZeroFunctor 2 1).obj ![⦋3⦌, ⦋5⦌] 1).len = 5 ∧
    ((appendZeroFunctor 2 1).obj ![⦋3⦌, ⦋5⦌] 2).len = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg SimplexCategory.len (appendZeroFunctor_obj_castSucc 2 ![⦋3⦌, ⦋5⦌] 0)
  · exact congrArg SimplexCategory.len (appendZeroFunctor_obj_castSucc 2 ![⦋3⦌, ⦋5⦌] 1)
  · exact congrArg SimplexCategory.len (appendZeroFunctor_obj_last 2 ![⦋3⦌, ⦋5⦌])

/-- Appending `m` entries `⦋0⦌` to a multi-index, on multi-indices. -/
theorem appendZeroFunctor_obj_eq_append (k m : ℕ) (l : Fin k → SimplexCategory) :
    (appendZeroFunctor k m).obj l = Fin.append l fun _ => ⦋0⦌ := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    exact Functor.congr_obj (appendZeroFunctor_comp_eval_castAdd k m j) l
  · rw [Fin.append_right]
    exact Functor.congr_obj (appendZeroFunctor_comp_eval_natAdd k m i) l

/-- With one entry, appending two entries `⦋0⦌` to the multi-index `(3)` gives `(3, 0, 0)`. -/
theorem appendZeroFunctor_len_example_two :
    ((appendZeroFunctor 1 2).obj ![⦋3⦌] 0).len = 3 ∧
    ((appendZeroFunctor 1 2).obj ![⦋3⦌] 1).len = 0 ∧
    ((appendZeroFunctor 1 2).obj ![⦋3⦌] 2).len = 0 := by
  rw [appendZeroFunctor_obj_eq_append]
  exact ⟨rfl, rfl, rfl⟩

/-- Appending no entry does nothing. -/
theorem appendZeroFunctor_zero (k : ℕ) : appendZeroFunctor k 0 = 𝟭 _ :=
  Functor.pi_ext _ _ fun j => appendZeroFunctor_comp_eval_castAdd k 0 j

/-- Appending `m + 1` entries `⦋0⦌` is appending `m` of them and then one more. -/
theorem appendZeroFunctor_succ (k m : ℕ) :
    appendZeroFunctor k (m + 1) = appendZeroFunctor k m ⋙ appendZeroFunctor (k + m) 1 := by
  refine Functor.pi_ext _ _ fun j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · exact (appendZeroFunctor_comp_eval_natAdd k (m + 1) (Fin.last m)).trans
      (congrArg (fun F => appendZeroFunctor k m ⋙ F)
        (appendZeroFunctor_comp_eval_last (k + m))).symm
  · refine Eq.trans ?_ (congrArg (fun F => appendZeroFunctor k m ⋙ F)
      (appendZeroFunctor_comp_eval_castSucc (k + m) j)).symm
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · exact (appendZeroFunctor_comp_eval_castAdd k (m + 1) j).trans
        (appendZeroFunctor_comp_eval_castAdd k m j).symm
    · exact (appendZeroFunctor_comp_eval_natAdd k (m + 1) i.castSucc).trans
        (appendZeroFunctor_comp_eval_natAdd k m i).symm

/-- A morphism of the simplex category between two objects that are `⦋0⦌` is an isomorphism. -/
theorem isIso_of_eq_zero {a b : SimplexCategory} (ha : a = ⦋0⦌) (hb : b = ⦋0⦌) (f : a ⟶ b) :
    IsIso f := by
  subst ha hb
  have h : f = 𝟙 _ := Subsingleton.elim _ _
  rw [h]
  infer_instance

/-- On a multi-index whose last entry is `⦋0⦌` the morphism `collapseLast` is an isomorphism. -/
theorem isIso_collapseLast_app (k : Fin (n + 1) → SimplexCategory) (hk : k (Fin.last n) = ⦋0⦌) :
    IsIso ((collapseLast n).app k) := by
  rw [isIso_pi_iff]
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · exact isIso_of_eq_zero hk (appendZeroFunctor_obj_last n _) _
  · rw [collapseLast_app_castSucc]
    exact (eqToIso (appendZeroFunctor_obj_castSucc n ((initFunctor n).obj k) j).symm).isIso_hom

end Index

/-! ### Truncation -/

section Truncation

variable {n : ℕ}

/-- The level of the truncation at a multi-index `l` is the level of the diagram at `l` followed
by `⦋0⦌`. -/
theorem truncation_obj_obj (X : NUpleSimplicialSpace.{u} (n + 1)) (l : Fin n → SimplexCategory) :
    ((truncation n 1).obj X).obj (op l) = X.obj (op (Fin.snoc l ⦋0⦌)) :=
  congrArg (fun t => X.obj (op t)) (appendZeroFunctor_obj l)

/-- The level of the truncation at a multi-index `l` is the level of the diagram at `l` followed
by `m` entries `⦋0⦌`. -/
theorem truncation_obj_obj_append (k m : ℕ) (X : NUpleSimplicialSpace.{u} (k + m))
    (l : Fin k → SimplexCategory) :
    ((truncation k m).obj X).obj (op l) = X.obj (op (Fin.append l fun _ => ⦋0⦌)) :=
  congrArg (fun t => X.obj (op t)) (appendZeroFunctor_obj_eq_append k m l)

/-- Discarding no direction does nothing. -/
theorem truncation_zero (k : ℕ) : truncation.{u} k 0 = 𝟭 (NUpleSimplicialSpace.{u} k) := by
  show (Functor.whiskeringLeft _ _ _).obj (appendZeroFunctor k 0).op = _
  rw [appendZeroFunctor_zero]
  rfl

/-- Discarding `m + 1` directions is discarding the last one and then `m` more: the general
truncation is made of the truncations by one direction. -/
theorem truncation_succ (k m : ℕ) :
    truncation.{u} k (m + 1) = truncation (k + m) 1 ⋙ truncation k m :=
  congrArg (fun F : (Fin k → SimplexCategory) ⥤ (Fin (k + m + 1) → SimplexCategory) =>
    (Functor.whiskeringLeft _ _ _).obj F.op) (appendZeroFunctor_succ k m)

/-- The structure maps of the truncation are those of the diagram in the directions before the
last: the slice of the truncation in a direction `i` is the slice of the diagram in the same
direction, at the multi-index followed by `⦋0⦌`. -/
theorem truncation_obj_slice (X : NUpleSimplicialSpace.{u} (n + 1)) (i : Fin n)
    (l : Fin n → SimplexCategory) :
    ((truncation n 1).obj X).slice i l = X.slice i.castSucc (Fin.snoc l ⦋0⦌) := by
  have h : sliceFunctor i l ⋙ appendZeroFunctor n 1 = sliceFunctor i.castSucc (Fin.snoc l ⦋0⦌) := by
    refine Functor.pi_ext _ _ fun j => ?_
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have h₂ : sliceFunctor i.castSucc (Fin.snoc l ⦋0⦌) ⋙
          Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) (Fin.last n) =
          (Functor.const _).obj (Fin.snoc (α := fun _ => SimplexCategory) l ⦋0⦌ (Fin.last n)) :=
        if_neg (Fin.castSucc_lt_last i).ne'
      rw [h₂, Fin.snoc_last]
      exact congrArg (fun F => sliceFunctor i l ⋙ F) (appendZeroFunctor_comp_eval_last n)
    · refine (congrArg (fun F => sliceFunctor i l ⋙ F)
        (appendZeroFunctor_comp_eval_castSucc n j)).trans ?_
      by_cases hji : j = i
      · subst hji
        exact (if_pos rfl : (if j = j then 𝟭 SimplexCategory else _) = _).trans
          (if_pos rfl : (if j.castSucc = j.castSucc then 𝟭 SimplexCategory else _) = _).symm
      · have h₂ : sliceFunctor i.castSucc (Fin.snoc l ⦋0⦌) ⋙
            Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.castSucc =
            (Functor.const _).obj (Fin.snoc (α := fun _ => SimplexCategory) l ⦋0⦌ j.castSucc) :=
          if_neg fun h => hji (Fin.castSucc_injective _ h)
        rw [h₂, Fin.snoc_castSucc]
        exact if_neg hji
  exact congrArg (fun F : SimplexCategory ⥤ (Fin (n + 1) → SimplexCategory) => F.op ⋙ X) h

/-- The truncation of a constant diagram is constant. -/
theorem truncation_obj_const (K : SSet.{u}) :
    (truncation n 1).obj (const (n + 1) K) = const n K :=
  rfl

/-- Truncation undoes extension on maps as on diagrams: extending a map of diagrams by a
constant last direction and truncating gives the map back. -/
theorem truncation_map_extensionFunctor_map {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) :
    (truncation n 1).map ((extensionFunctor n).map f) =
      eqToHom (truncation_obj_extension X) ≫ f ≫ eqToHom (truncation_obj_extension Y).symm := by
  have h := (extensionAdjunction n).unit.naturality f
  rw [extensionAdjunction_unit_app, extensionAdjunction_unit_app] at h
  rw [← cancel_epi (eqToHom (truncation_obj_extension X).symm)]
  simpa using h.symm

/-- The interval put in a direction before the last is kept by truncation. -/
theorem truncation_obj_intervalInDirection_castSucc (i : Fin n) :
    (truncation n 1).obj (intervalInDirection.{u} i.castSucc) = intervalInDirection i :=
  congrArg (fun F : (Fin n → SimplexCategory) ⥤ SimplexCategory =>
    F.op ⋙ (Δ[1] : SSet.{u}) ⋙ SimplicialObject.const (Type u))
    (appendZeroFunctor_comp_eval_castSucc n i)

/-- The interval put in the last direction is cut down to its end points by truncation: every
level of the truncation is the discrete simplicial set on the two vertices of the interval. -/
theorem truncation_obj_intervalInDirection_last :
    (truncation n 1).obj (intervalInDirection.{u} (Fin.last n)) =
      const n ((SimplicialObject.const (Type u)).obj ((Δ[1] : SSet.{u}) _⦋0⦌)) := by
  have h' : (truncation n 1).obj (intervalInDirection.{u} (Fin.last n)) =
      ((Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌).op ⋙ (Δ[1] : SSet.{u}) ⋙
        SimplicialObject.const (Type u) :=
    congrArg (fun F : (Fin n → SimplexCategory) ⥤ SimplexCategory =>
      F.op ⋙ (Δ[1] : SSet.{u}) ⋙ SimplicialObject.const (Type u))
      (appendZeroFunctor_comp_eval_last n)
  rw [h']
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun k l f => ?_
  simp

/-- The interval put in a direction that is kept is kept by truncation. -/
theorem truncation_obj_intervalInDirection_castAdd (k m : ℕ) (i : Fin k) :
    (truncation k m).obj (intervalInDirection.{u} (Fin.castAdd m i)) = intervalInDirection i :=
  congrArg (fun F : (Fin k → SimplexCategory) ⥤ SimplexCategory =>
    F.op ⋙ (Δ[1] : SSet.{u}) ⋙ SimplicialObject.const (Type u))
    (appendZeroFunctor_comp_eval_castAdd k m i)

/-- The interval put in a direction that is discarded is cut down to its end points by
truncation: every level of the truncation is the discrete simplicial set on the two vertices of
the interval. -/
theorem truncation_obj_intervalInDirection_natAdd (k m : ℕ) (i : Fin m) :
    (truncation k m).obj (intervalInDirection.{u} (Fin.natAdd k i)) =
      const k ((SimplicialObject.const (Type u)).obj ((Δ[1] : SSet.{u}) _⦋0⦌)) := by
  have h' : (truncation k m).obj (intervalInDirection.{u} (Fin.natAdd k i)) =
      ((Functor.const (Fin k → SimplexCategory)).obj ⦋0⦌).op ⋙ (Δ[1] : SSet.{u}) ⋙
        SimplicialObject.const (Type u) :=
    congrArg (fun F : (Fin k → SimplexCategory) ⥤ SimplexCategory =>
      F.op ⋙ (Δ[1] : SSet.{u}) ⋙ SimplicialObject.const (Type u))
      (appendZeroFunctor_comp_eval_natAdd k m i)
  rw [h']
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun k l f => ?_
  simp

/-- The truncation of the interval put in a direction that is discarded has two vertices in
every level, whichever of the discarded directions it is. -/
theorem card_truncation_obj_intervalInDirection_natAdd (k m : ℕ) (i : Fin m)
    (l : Fin k → SimplexCategory) :
    Nat.card ((((truncation k m).obj (intervalInDirection.{u} (Fin.natAdd k i))).obj
      (op l)) _⦋0⦌) = 2 := by
  rw [truncation_obj_intervalInDirection_natAdd]
  show Nat.card ((Δ[1] : SSet.{u}) _⦋0⦌) = 2
  rw [Nat.card_congr SSet.stdSimplex.obj₀Equiv, Nat.card_fin]

/-- The truncation of the interval put in the last direction has two vertices in every level,
although the level `(1, …, 1)` of the interval put in that direction has three: the edge from
`0` to `1` is discarded. -/
theorem card_truncation_obj_intervalInDirection_last (l : Fin n → SimplexCategory) :
    Nat.card ((((truncation n 1).obj (intervalInDirection.{u} (Fin.last n))).obj (op l)) _⦋0⦌) =
      2 := by
  rw [truncation_obj_intervalInDirection_last]
  show Nat.card ((Δ[1] : SSet.{u}) _⦋0⦌) = 2
  rw [Nat.card_congr SSet.stdSimplex.obj₀Equiv, Nat.card_fin]

/-- The truncation of the interval put in a direction before the last has three vertices in
the level `(1, …, 1)`: the edges in that direction are kept. -/
theorem card_truncation_obj_intervalInDirection_castSucc (i : Fin n) :
    Nat.card ((((truncation n 1).obj (intervalInDirection.{u} i.castSucc)).obj
      (op fun _ => ⦋1⦌)) _⦋0⦌) = 3 := by
  rw [truncation_obj_intervalInDirection_castSucc]
  exact (card_levels_intervalInDirection i).2

/-- The truncation functor restricts a map of diagrams to the levels with last index `0`. -/
theorem truncation_map_app {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    (l : Fin n → SimplexCategory) :
    ((truncation n 1).map f).app (op l) = f.app (op ((appendZeroFunctor n 1).obj l)) :=
  rfl

end Truncation

/-! ### The map from the truncation -/

section Iota

variable {n : ℕ}

/-- The counit of the adjunction between extension and truncation is the map from the extended
truncation to the diagram. -/
theorem extensionAdjunction_counit : (extensionAdjunction.{u} n).counit = truncation.ι n := by
  ext X k : 4
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The universal property of the map from the extended truncation: every map to a diagram `X`
from a diagram that is constant in the last direction factors through it in exactly one way. -/
theorem existsUnique_map_comp_ι (X : NUpleSimplicialSpace.{u} (n + 1))
    (Y : NUpleSimplicialSpace.{u} n) (f : (extensionFunctor n).obj Y ⟶ X) :
    ∃! g : Y ⟶ (truncation n 1).obj X,
      (extensionFunctor n).map g ≫ (truncation.ι n).app X = f := by
  have key : ∀ g : Y ⟶ (truncation n 1).obj X,
      (extensionFunctor n).map g ≫ (truncation.ι n).app X =
        ((extensionAdjunction n).homEquiv Y X).symm g := fun g =>
    (congrArg (fun t : truncation n 1 ⋙ extensionFunctor n ⟶ 𝟭 _ =>
      (extensionFunctor n).map g ≫ t.app X) extensionAdjunction_counit.symm).trans
      (Adjunction.homEquiv_counit (extensionAdjunction n) Y X g).symm
  refine ⟨(extensionAdjunction n).homEquiv Y X f, ?_, fun g hg => ?_⟩
  · exact (key _).trans (Equiv.symm_apply_apply _ _)
  · exact ((Equiv.apply_symm_apply _ _).symm.trans
      (congrArg ((extensionAdjunction n).homEquiv Y X) ((key g).symm.trans hg)))

/-- On a level `k` the map from the extended truncation is the map that the diagram assigns to
`collapseLast`, the map from `k` to `k` with `⦋0⦌` put in the last place: a degeneracy in the
last direction. -/
theorem ι_app_app (X : NUpleSimplicialSpace.{u} (n + 1)) (k : Fin (n + 1) → SimplexCategory) :
    ((truncation.ι n).app X).app (op k) = X.map ((collapseLast n).app k).op :=
  rfl

/-- The map from the extended truncation is an isomorphism on every level whose last index
is `0`: there the truncation and the diagram have the same spaces. -/
theorem isIso_ι_app (X : NUpleSimplicialSpace.{u} (n + 1)) (k : Fin (n + 1) → SimplexCategory)
    (hk : k (Fin.last n) = ⦋0⦌) : IsIso (((truncation.ι n).app X).app (op k)) := by
  have h := isIso_collapseLast_app k hk
  show IsIso (X.map ((collapseLast n).app k).op)
  infer_instance

/-- The map from the extended truncation is an isomorphism on the level `(0, …, 0)`: the
truncation has the objects of the diagram. -/
theorem isIso_ι_app_zeroIndex (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsIso (((truncation.ι n).app X).app (op (zeroIndex (n + 1)))) :=
  isIso_ι_app X _ rfl

/-- For a diagram that is constant in the last direction nothing is lost: the map from the
extended truncation is an isomorphism. -/
theorem isIso_ι_extension (X : NUpleSimplicialSpace.{u} n) :
    IsIso ((truncation.ι n).app ((extensionFunctor n).obj X)) := by
  have h : ∀ k : (Fin (n + 1) → SimplexCategory)ᵒᵖ,
      IsIso (((truncation.ι n).app ((extensionFunctor n).obj X)).app k) := fun k => by
    have h₁ : IsIso ((initFunctor n).map ((collapseLast n).app k.unop)) := by
      rw [isIso_pi_iff]
      intro j
      show IsIso ((collapseLast n).app k.unop j.castSucc)
      rw [collapseLast_app_castSucc]
      exact (eqToIso
        (appendZeroFunctor_obj_castSucc n ((initFunctor n).obj k.unop) j).symm).isIso_hom
    show IsIso (X.map ((initFunctor n).map ((collapseLast n).app k.unop)).op)
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The map from the extended truncation is not onto in general: for the interval put in the
last direction, the edge from `0` to `1`, a point of the level `(1, …, 1)`, is not in its
image. -/
theorem ι_intervalInDirection_ne
    (x : (((extensionFunctor n).obj
      ((truncation n 1).obj (intervalInDirection.{u} (Fin.last n)))).obj
        (op fun _ => ⦋1⦌)) _⦋0⦌) :
    (((truncation.ι n).app (intervalInDirection.{u} (Fin.last n))).app
        (op fun _ => ⦋1⦌)).app (op ⦋0⦌) x ≠ SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
  have key : ∀ (b : SimplexCategory) (_ : b = ⦋0⦌) (g : ⦋1⦌ ⟶ b)
      (y : (Δ[1] : SSet.{u}).obj (op b)),
      (Δ[1] : SSet.{u}).map g.op y ≠ SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    intro b hb g y e
    subst hb
    have e' := congrArg SSet.stdSimplex.objEquiv e
    rw [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e'
    have h0 := congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => t.toOrderHom 0) e'
    have h1 := congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => t.toOrderHom 1) e'
    have hg : g.toOrderHom 0 = g.toOrderHom 1 :=
      (Subsingleton.elim (α := Fin 1) _ _ :)
    have h2 : (0 : Fin 2) = 1 := h0.symm.trans ((congrArg _ hg).trans h1)
    exact absurd h2 (by decide)
  exact key _ (appendZeroFunctor_obj_last n _) _ x

end Iota

/-! ### Complete and hybrid Segal spaces -/

section Segal

variable {n : ℕ}

/-- Freezing a place of a multi-index and then appending `⦋0⦌` is appending `⦋0⦌` and then
freezing the same place. -/
theorem freezeFunctor_comp_appendZeroFunctor (i : Fin n) (k : Fin n → SimplexCategory) :
    freezeFunctor i k ⋙ appendZeroFunctor n 1 =
      appendZeroFunctor n 1 ⋙ freezeFunctor i.castSucc (Fin.snoc k ⦋0⦌) := by
  refine Functor.pi_ext _ _ fun j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have h₁ : (freezeFunctor i k ⋙ appendZeroFunctor n 1) ⋙
        Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) (Fin.last n) =
        (Functor.const _).obj ⦋0⦌ :=
      congrArg (fun F => freezeFunctor i k ⋙ F) (appendZeroFunctor_comp_eval_last n)
    have h₂ : freezeFunctor i.castSucc (Fin.snoc k ⦋0⦌) ⋙
        Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) (Fin.last n) =
        Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) (Fin.last n) := by
      show (if Fin.last n < i.castSucc then (Functor.const _).obj _
        else if Fin.last n = i.castSucc then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) (Fin.last n)) = _
      rw [if_neg (Fin.castSucc_lt_last i).not_gt, if_neg (Fin.castSucc_lt_last i).ne']
    have h₃ : (appendZeroFunctor n 1 ⋙ freezeFunctor i.castSucc (Fin.snoc k ⦋0⦌)) ⋙
        Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) (Fin.last n) =
        (Functor.const _).obj ⦋0⦌ :=
      (congrArg (fun F => appendZeroFunctor n 1 ⋙ F) h₂).trans (appendZeroFunctor_comp_eval_last n)
    exact h₁.trans h₃.symm
  · have h₁ : (freezeFunctor i k ⋙ appendZeroFunctor n 1) ⋙
        Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.castSucc =
        freezeFunctor i k ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) j :=
      congrArg (fun F => freezeFunctor i k ⋙ F) (appendZeroFunctor_comp_eval_castSucc n j)
    refine h₁.trans ?_
    show (if j < i then (Functor.const _).obj (k j)
        else if j = i then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin n => SimplexCategory) j) =
      appendZeroFunctor n 1 ⋙ (if j.castSucc < i.castSucc then
          (Functor.const _).obj (Fin.snoc (α := fun _ => SimplexCategory) k ⦋0⦌ j.castSucc)
        else if j.castSucc = i.castSucc then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.castSucc)
    rw [Fin.snoc_castSucc]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    split_ifs
    · rfl
    · rfl
    · exact (appendZeroFunctor_comp_eval_castSucc n j).symm

/-- Appending `⦋0⦌` to a multi-index with `⦋0⦌` put after the place `i` gives the longer
multi-index with `⦋0⦌` put after the same place. -/
theorem snoc_zeroAfter (i : Fin n) (k : Fin n → SimplexCategory) :
    Fin.snoc (α := fun _ => SimplexCategory) (zeroAfter i k) ⦋0⦌ =
      zeroAfter i.castSucc (Fin.snoc (α := fun _ => SimplexCategory) k ⦋0⦌) := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Fin.snoc_last, zeroAfter_of_lt _ _ (Fin.castSucc_lt_last i)]
  · rw [Fin.snoc_castSucc]
    by_cases h : i < j
    · rw [zeroAfter_of_lt _ _ h, zeroAfter_of_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 h)]
    · rw [zeroAfter_of_le _ _ (not_lt.1 h),
        zeroAfter_of_le _ _ (Fin.castSucc_le_castSucc_iff.2 (not_lt.1 h)), Fin.snoc_castSucc]

/-- The truncation of an (n+1)-uple Segal space is an n-uple Segal space. -/
theorem isNUpleSegal_truncation_obj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsNUpleSegal X) : IsNUpleSegal ((truncation n 1).obj X) := fun i k => by
  rw [truncation_obj_slice]
  exact h _ _

/-- The truncation of an (n+1)-fold Segal space is an n-fold Segal space. -/
theorem isNFoldSegal_truncation_obj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsNFoldSegal X) : IsNFoldSegal ((truncation n 1).obj X) := by
  refine ⟨isNUpleSegal_truncation_obj h.1, fun i k => ?_⟩
  have e : (freezeFunctor i k).op ⋙ (truncation n 1).obj X =
      (appendZeroFunctor n 1).op ⋙ (freezeFunctor i.castSucc (Fin.snoc k ⦋0⦌)).op ⋙ X :=
    congrArg (fun F : (Fin n → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) => F.op ⋙ X)
      (freezeFunctor_comp_appendZeroFunctor i k)
  rw [e]
  exact (h.2 i.castSucc (Fin.snoc k ⦋0⦌)).comp (appendZeroFunctor n 1)

/-- The truncation satisfies the completeness condition in a direction where the diagram
does. -/
theorem satisfiesCSS_truncation_obj {X : NUpleSimplicialSpace.{u} (n + 1)} {i : Fin n}
    (h : SatisfiesCSS X i.castSucc) : SatisfiesCSS ((truncation n 1).obj X) i := fun k => by
  rw [truncation_obj_slice, snoc_zeroAfter]
  exact h _

/-- The truncation of a complete (n+1)-fold Segal space is a complete n-fold Segal space: the
truncation of an `(∞, n+1)`-category is an `(∞, n)`-category. -/
theorem isCompleteNFoldSegal_truncation_obj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) : IsCompleteNFoldSegal ((truncation n 1).obj X) :=
  ⟨isNFoldSegal_truncation_obj h.1, fun _ => h.2.1 _,
    fun i => satisfiesCSS_truncation_obj (h.2.2 i.castSucc)⟩

/-- The truncation satisfies the discreteness condition at a place where the diagram does. -/
theorem satisfiesSC_truncation_obj {X : NUpleSimplicialSpace.{u} (n + 1)} {j : Fin n}
    (h : SatisfiesSC X j.castSucc) : SatisfiesSC ((truncation n 1).obj X) j := fun k => by
  obtain ⟨S, α, hα⟩ := h (Fin.snoc k ⦋0⦌)
  have e' : (freezeFunctor j k).op ⋙ (truncation n 1).obj X =
      (appendZeroFunctor n 1).op ⋙ (freezeFunctor j.castSucc (Fin.snoc k ⦋0⦌)).op ⋙ X :=
    congrArg (fun F : (Fin n → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) => F.op ⋙ X)
      (freezeFunctor_comp_appendZeroFunctor j k)
  refine ⟨S, eqToHom e' ≫ Functor.whiskerLeft (appendZeroFunctor n 1).op α, fun x => ?_⟩
  rw [NatTrans.comp_app, eqToHom_app]
  exact (isWeakEquivalence_of_isIso _).comp (hα _)

/-- The truncation of an m-hybrid (n+1)-fold Segal space is an m-hybrid n-fold Segal space. -/
theorem isHybrid_truncation_obj {X : NUpleSimplicialSpace.{u} (n + 1)} {m : ℕ}
    (h : IsHybrid m X) : IsHybrid m ((truncation n 1).obj X) :=
  ⟨isNFoldSegal_truncation_obj h.1, fun _ => h.2.1 _,
    fun i hi => satisfiesCSS_truncation_obj (h.2.2.1 i.castSucc hi),
    fun j hj => satisfiesSC_truncation_obj (h.2.2.2 j.castSucc hj)⟩

/-- The truncation of a complete (k+m)-fold Segal space is a complete k-fold Segal space, for
every number `m` of discarded directions: the truncation of an `(∞, k+m)`-category is an
`(∞, k)`-category. -/
theorem isCompleteNFoldSegal_truncation_obj_add (k : ℕ) :
    ∀ (m : ℕ) {X : NUpleSimplicialSpace.{u} (k + m)},
      IsCompleteNFoldSegal X → IsCompleteNFoldSegal ((truncation k m).obj X)
  | 0, X, h => by
    rw [truncation_zero]
    exact h
  | m + 1, X, h => by
    rw [truncation_succ]
    exact isCompleteNFoldSegal_truncation_obj_add k m (isCompleteNFoldSegal_truncation_obj h)

/-- The truncation of a j-hybrid (k+m)-fold Segal space is a j-hybrid k-fold Segal space, for
every number `m` of discarded directions. -/
theorem isHybrid_truncation_obj_add (k : ℕ) {j : ℕ} :
    ∀ (m : ℕ) {X : NUpleSimplicialSpace.{u} (k + m)},
      IsHybrid j X → IsHybrid j ((truncation k m).obj X)
  | 0, X, h => by
    rw [truncation_zero]
    exact h
  | m + 1, X, h => by
    rw [truncation_succ]
    exact isHybrid_truncation_obj_add k m (isHybrid_truncation_obj h)

/-- A diagram is a complete n-fold Segal space exactly when its extension is a complete
(n+1)-fold Segal space. -/
theorem isCompleteNFoldSegal_extensionFunctor_obj_iff (X : NUpleSimplicialSpace.{u} n) :
    IsCompleteNFoldSegal ((extensionFunctor n).obj X) ↔ IsCompleteNFoldSegal X :=
  ⟨fun h => truncation_obj_extension X ▸ isCompleteNFoldSegal_truncation_obj h,
    isCompleteNFoldSegal_extensionFunctor_obj⟩

end Segal

/-! ### One direction -/

section OneDirection

/-- One direction: the truncation of a simplicial space `X`, regarded as a diagram with one
direction, is its zeroth space `X_0`. -/
theorem truncation_obj_ofSimplicial (X : SimplicialObject SSet.{u}) :
    (truncation 0 1).obj (ofSimplicial.obj X) = const 0 (X _⦋0⦌) := by
  obtain ⟨K, hK⟩ := exists_eq_const_zero ((truncation 0 1).obj (ofSimplicial.obj X))
  have h : X.obj (op ((appendZeroFunctor 0 1).obj (zeroIndex 0) (Fin.last 0))) = K :=
    congrArg (fun Z : NUpleSimplicialSpace.{u} 0 => Z.obj (op (zeroIndex 0))) hK
  rw [appendZeroFunctor_obj_last] at h
  rw [hK, ← h]

/-- The truncation of the nerve of a monoid, a category with one object, is a point, whatever
the monoid is. -/
theorem card_truncation_obj_nerve_singleObj (M : Type u) [Monoid M]
    (l : Fin 0 → SimplexCategory) :
    Nat.card ((((truncation 0 1).obj
      (ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete))).obj (op l)) _⦋0⦌) = 1 := by
  rw [truncation_obj_ofSimplicial]
  show Nat.card ((nerve (SingleObj M)) _⦋0⦌) = 1
  have : Subsingleton ((nerve (SingleObj M)) _⦋0⦌) := nerveEquiv.subsingleton
  have : Nonempty ((nerve (SingleObj M)) _⦋0⦌) := ⟨nerveEquiv.symm (SingleObj.star M)⟩
  exact Nat.card_unique

/-- One direction: the extended truncation of a simplicial space `X` is the constant simplicial
space on `X_0`. -/
theorem extensionFunctor_obj_truncation_obj_ofSimplicial (X : SimplicialObject SSet.{u}) :
    (extensionFunctor 0).obj ((truncation 0 1).obj (ofSimplicial.obj X)) = const 1 (X _⦋0⦌) := by
  rw [truncation_obj_ofSimplicial]
  rfl

/-- One direction: on the first space of a simplicial space `X` the map from the extended
truncation is the degeneracy map from `X_0` to `X_1`. -/
theorem ι_app_ofSimplicial (X : SimplicialObject SSet.{u}) :
    ((truncation.ι 0).app (ofSimplicial.obj X)).app (op fun _ => ⦋1⦌) =
      eqToHom (congrArg (fun Z : NUpleSimplicialSpace.{u} 1 => Z.obj (op fun _ => ⦋1⦌))
        (extensionFunctor_obj_truncation_obj_ofSimplicial X)) ≫ X.σ 0 := by
  have key : ∀ (b : SimplexCategory) (hb : b = ⦋0⦌) (g : ⦋1⦌ ⟶ b),
      X.map g.op = eqToHom (congrArg (fun t => X.obj (op t)) hb) ≫ X.σ 0 := by
    intro b hb g
    subst hb
    have hg : g = SimplexCategory.σ 0 := Subsingleton.elim _ _
    rw [hg, eqToHom_refl, Category.id_comp]
    rfl
  exact key _ (appendZeroFunctor_obj_last 0 ((initFunctor 0).obj fun _ => ⦋1⦌))
    ((collapseLast 0).app (fun _ => ⦋1⦌) (Fin.last 0))

/-- The nerve of a monoid: an arrow `g` other than the unit is not in the image of the map from
the extended truncation, which has the identity arrows only. When the monoid is a group all
arrows are invertible, so the truncation of a Segal space that is not complete does not hold
its invertible arrows. -/
theorem ι_nerve_singleObj_ne (M : Type u) [Monoid M] (g : M) (hg : g ≠ 1)
    (x : (((extensionFunctor 0).obj ((truncation 0 1).obj
      (ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete)))).obj (op fun _ => ⦋1⦌)) _⦋0⦌) :
    (((truncation.ι 0).app (ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete))).app
        (op fun _ => ⦋1⦌)).app (op ⦋0⦌) x ≠
      ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) g := by
  intro h
  rw [ι_app_ofSimplicial] at h
  exact hg (eq_one_of_σ_eq_mk₁ M g _ h)

/-- Truncation does not commute with completion. The nerve of the category with two objects
and exactly one morphism between any two of them is a Segal space that is not complete; the
functor to the one-point category induces a completion of it. The truncation of this completion
map is the map from the two objects to the point, which is no completion of the truncation: a
Segal space has to be completed before it is truncated. -/
theorem not_isCompletion_truncation_map_nerveMap_codiscrete_bool :
    IsCompletion (discreteSpace.map (nerveMap (Functor.star (Codiscrete Bool)))) ∧
      ¬ IsCompletion ((truncation 0 1).map
        (discreteSpace.map (nerveMap (Functor.star (Codiscrete Bool))))) := by
  refine ⟨isCompletion_nerveMap_codiscrete_bool.1, fun h => ?_⟩
  have h₁ : IsWeakEquivalence ((discreteSpace.map
      (nerveMap (Functor.star (Codiscrete Bool)))).app
        (op ((appendZeroFunctor 0 1).obj (zeroIndex 0)))) :=
    ((isCompletion_zero_iff _).1 h).2
  have hk : (appendZeroFunctor 0 1).obj (zeroIndex 0) = zeroIndex 1 := by
    funext j
    obtain rfl : j = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    exact appendZeroFunctor_obj_last 0 _
  rw [hk] at h₁
  exact not_isWeakEquivalence_nerveMap_codiscrete_bool_app.2 h₁

/-- One direction: a simplicial space `X` is a complete Segal space exactly when it is a Segal
space and the map from its extended truncation is, on the first space, a weak equivalence onto
the space of invertible arrows: the truncation `X_0` then holds the invertible arrows. -/
theorem isCompleteSegalSpace_iff_exists_comp_ι_eq (X : SimplicialObject SSet.{u}) :
    IsCompleteSegalSpace X ↔
      IsSegalSpace X ∧
        ∃ φ : ((extensionFunctor 0).obj ((truncation 0 1).obj (ofSimplicial.obj X))).obj
            (op fun _ => ⦋1⦌) ⟶ (invSpace X : SSet.{u}),
          φ ≫ (invSpace X).ι =
            ((truncation.ι 0).app (ofSimplicial.obj X)).app (op fun _ => ⦋1⦌) ∧
          IsWeakEquivalence φ := by
  have h₀ := congrArg (fun Z : NUpleSimplicialSpace.{u} 1 => Z.obj (op fun _ => ⦋1⦌))
    (extensionFunctor_obj_truncation_obj_ofSimplicial X)
  refine (isCompleteSegalSpace_iff_exists X).trans (and_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨φ, hφ, hw⟩
    refine ⟨eqToHom h₀ ≫ φ, ?_, (isWeakEquivalence_of_isIso _).comp hw⟩
    rw [Category.assoc, hφ, ι_app_ofSimplicial]
  · rintro ⟨φ, hφ, hw⟩
    refine ⟨eqToHom h₀.symm ≫ φ, ?_, (isWeakEquivalence_of_isIso _).comp hw⟩
    rw [Category.assoc, hφ, ι_app_ofSimplicial, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]

end OneDirection

end HigherCat
