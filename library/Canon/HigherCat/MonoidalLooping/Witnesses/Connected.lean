import Canon.HigherCat.MonoidalLooping
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherCat.EnMonoidal.Sanity
import Canon.Lemmas.HigherCat.NFoldLoopingMonoidal

/-!
# Connected higher categories have only iterated identities in low degrees

The bar construction of an `E_k`-monoidal `(∞, n)`-category is connected below degree `k`: its
spaces of objects, of 1-morphisms, and so on up to degree `k - 1`, are contractible. Connectivity
implies that below degree `k` all morphisms are equivalent to iterated identities, a condition
that Dwyer–Kan equivalences carry along, and under which a map is a Dwyer–Kan equivalence as soon
as it is one on the k-fold loopings.

## Main statements

* `HigherCat.hasOnlyIdentitiesBelow_of_isJConnected`
* `HigherCat.HasOnlyIdentitiesBelow.map`
* `HigherCat.isDwyerKanEquivalence_of_iteratedLoopingMap`
* `HigherCat.EnMonoidalCategory.isJConnected_bar`
-/

universe u

open CategoryTheory MonoidalCategory Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {n k : ℕ}

/-- In a connected n-uple simplicial space with Kan levels any two objects lie in one path
component of the space of objects. -/
theorem IsJConnected.π₀_mk_eq {X : NUpleSimplicialSpace.{u} (n + 1)} (hc : IsJConnected 0 X)
    (a b : X.Obj) : SSet.π₀.mk a = SSet.π₀.mk b := by
  have hsub : Subsingleton (SSet.π₀ (𝟙_ SSet.{u})) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    rw [(subsingleton_vertices_of_isTerminal
      CartesianMonoidalCategory.isTerminalTensorUnit).elim a b]
  exact hc.isWeakEquivalence_toUnit_obj.bijective_mapπ₀.1 (hsub.elim (SSet.mapπ₀ _ (SSet.π₀.mk a))
    (SSet.mapπ₀ _ (SSet.π₀.mk b)))

/-- In a connected n-uple simplicial space with Kan levels any two objects are equivalent: the
space of objects is weakly contractible, so the two are joined by an edge. -/
theorem IsJConnected.isEquivalentObj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hc : IsJConnected 0 X) (hk : SSet.KanComplex (X.obj (op (zeroIndex (n + 1)))))
    (a b : X.Obj) : IsEquivalentObj X a b := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ (hc.π₀_mk_eq a b)
  exact isEquivalentObj_of_edge X e

open Simplicial in
/-- The spaces of arrows of a connected and (j+1)-connected n-uple simplicial space with Kan
levels are `j`-connected. -/
theorem IsJConnected.homSpace {X : NUpleSimplicialSpace.{u} (n + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {j : ℕ} (h0 : IsJConnected 0 X)
    (h : IsJConnected (j + 1) X) (x y : X.Obj) : IsJConnected j (X.homSpace x y) := by
  intro i hi K
  refine isWeakEquivalence_toUnit_homSpace_obj kX x y _ ?_ ?_
  · exact (isJConnected_iff 0 X).1 h0 0 rfl _ rfl fun a ha => absurd ha (Fin.not_lt_zero a)
  · refine (isJConnected_iff (j + 1) X).1 h i.succ (by simp [hi]) _ ?_ fun a ha => ?_
    · show (freezeFunctor i fun _ => ⦋1⦌).obj K i = ⦋0⦌
      rw [freezeFunctor_obj_apply, if_neg (lt_irrefl i), if_pos rfl]
    · induction a using Fin.cases with
      | zero => rfl
      | succ a =>
        show (freezeFunctor i fun _ => ⦋1⦌).obj K a = ⦋1⦌
        rw [freezeFunctor_obj_apply, if_pos (Fin.succ_lt_succ_iff.1 ha)]

/-- Connectivity of an (n+k)-fold Segal space gives the condition on the morphisms of low degree:
below degree `k` it has only the iterated identities of any of its objects. -/
theorem hasOnlyIdentitiesBelow_of_isJConnected :
    ∀ (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)}, IsNFoldSegal X →
      (∀ j < k, IsJConnected j X) → ∀ x : X.Obj, HasOnlyIdentitiesBelow k X x
  | 0, _, _, _, _, _ => trivial
  | k + 1, n, X, hX, hc, x =>
    ⟨fun y => (hc 0 k.succ_pos).isEquivalentObj (n := n + k) (hX.kanComplex_level _) y x,
      hasOnlyIdentitiesBelow_of_isJConnected k (hX.homSpace (n := n + k) x x)
        (fun j hj => IsJConnected.homSpace (n := n + k) hX.kanComplex_level (hc 0 k.succ_pos)
          (hc (j + 1) (Nat.succ_lt_succ hj)) x x) (X.idHom x)⟩

/-- A Dwyer–Kan equivalence carries the condition on the morphisms of low degree to its target. -/
theorem HasOnlyIdentitiesBelow.map :
    ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)} {f : X ⟶ Y},
      IsDwyerKanEquivalence f → IsNFoldSegal Y → ∀ {x : X.Obj} {y : Y.Obj}, objMap f x = y →
        HasOnlyIdentitiesBelow k X x → HasOnlyIdentitiesBelow k Y y
  | 0, _, _, _, _, _, _, _, _, _, _ => trivial
  | k + 1, n, X, Y, f, hf, hY, x, y, h, hx => by
    refine ⟨fun b => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hf.1 b
      exact ha.symm.trans_of_isNFoldSegal (n := n + k + 1) hY
        (h ▸ IsEquivalentObj.map (n := n + k + 1) f (hx.1 a))
    · exact HasOnlyIdentitiesBelow.map k (hf.homSpaceMapOfEq (n := n + k) h h)
        (hY.homSpace (n := n + k) y y) (objMap_homSpaceMapOfEq_idHom (n := n + k) f h) hx.2

/-- A map from a connected (n+k)-fold Segal space to one that has only iterated identities below
degree `k` is a Dwyer–Kan equivalence as soon as it is one on the k-fold loopings. -/
theorem isDwyerKanEquivalence_of_iteratedLoopingMap :
    ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)} (f : X ⟶ Y), IsNFoldSegal X →
      IsNFoldSegal Y → (∀ j < k, IsJConnected j X) → ∀ {x : X.Obj} {y : Y.Obj}
      (h : objMap f x = y), HasOnlyIdentitiesBelow k Y y →
        IsDwyerKanEquivalence (iteratedLoopingMap k f h) → IsDwyerKanEquivalence f
  | 0, _, _, _, _, _, _, _, _, _, _, _, hf => hf
  | k + 1, n, X, Y, f, hX, hY, hc, x, y, h, hy, hf => by
    have key : IsDwyerKanEquivalence (homSpaceMapOfEq (n := n + k) f h h) :=
      isDwyerKanEquivalence_of_iteratedLoopingMap k _ (hX.homSpace (n := n + k) x x)
        (hY.homSpace (n := n + k) y y)
        (fun j hj => IsJConnected.homSpace (n := n + k) hX.kanComplex_level (hc 0 k.succ_pos)
          (hc (j + 1) (Nat.succ_lt_succ hj)) x x)
        (objMap_homSpaceMapOfEq_idHom (n := n + k) f h) hy.2 hf
    subst h
    refine ⟨fun b => ⟨x, (hy.1 b).symm⟩, fun a a' => ?_⟩
    exact (isDwyerKanEquivalence_homSpaceMap_iff_of_π₀ (n := n + k)
      (@isDwyerKanEquivalence_iff_of_levelwise (n + k)) f hX hY
      ((hc 0 k.succ_pos).π₀_mk_eq (n := n + k) x a)
      ((hc 0 k.succ_pos).π₀_mk_eq (n := n + k) x a')).1 key

/-- The bar construction of an `E_k`-monoidal `(∞, n)`-category is an (n+k)-fold Segal space. -/
theorem EnMonoidalCategory.isNFoldSegal_bar (D : EnMonoidalCategory.{u} k n) :
    IsNFoldSegal D.bar :=
  D.isIteratedMonoid.isHybrid.1.cast_comp (Nat.add_comm k n)

open Simplicial in
/-- The bar construction of an `E_k`-monoidal `(∞, n)`-category is connected below degree `k`. -/
theorem EnMonoidalCategory.isJConnected_bar (D : EnMonoidalCategory.{u} k n) (j : ℕ)
    (hj : j < k) : IsJConnected j D.bar := fun i hi K =>
  D.isIteratedMonoid.2.1 ⟨j, hj⟩ (fun a : Fin (k + n) =>
    (freezeFunctor i fun _ => ⦋1⦌).obj K (Fin.cast (Nat.add_comm k n) a)) (by
      have h : Fin.cast (Nat.add_comm k n) (Fin.castAdd n ⟨j, hj⟩) = i := Fin.ext hi.symm
      rw [h, freezeFunctor_obj_apply, if_neg (lt_irrefl i), if_pos rfl])

/-- The bar construction of an `E_k`-monoidal `(∞, n)`-category has an object, for `k = 0` its
unit. -/
theorem EnMonoidalCategory.exists_obj_bar (D : EnMonoidalCategory.{u} k n) :
    ∃ d : D.bar.Obj, ∀ hk : k = 0, D.unit hk = d := by
  rcases k with _ | k
  · exact ⟨D.unit rfl, fun _ => rfl⟩
  · have h : IsWeakEquivalence (CartesianMonoidalCategory.toUnit (D.bar.obj (op (zeroIndex _)))) :=
      (D.isJConnected_bar 0 k.succ_pos).isWeakEquivalence_toUnit_obj (n := n + k)
    obtain ⟨c, -⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk
      (SSet.yonedaEquiv (CartesianMonoidalCategory.toUnit (SSet.stdSimplex.obj (.mk 0)))))
    obtain ⟨d, -⟩ := SSet.π₀.mk_surjective c
    exact ⟨d, fun hk => absurd hk k.succ_ne_zero⟩

end HigherCat
