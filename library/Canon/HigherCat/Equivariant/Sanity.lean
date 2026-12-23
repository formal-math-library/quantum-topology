/-
Tests for equivariant mapping spaces, the universal space and homotopy fixed points.
-/
import Canon.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.EquivariantNerve
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# Tests for equivariant mapping spaces and homotopy fixed points

The simplices of the equivariant mapping space are the equivariant maps out of the product with a
standard simplex, and its vertices coming from maps are the maps of module objects; for a group
with a zero adjoined they are the pointed equivariant maps, out of the monoid acting on itself
they are the simplices of the target, and out of a point with the trivial action they are the
fixed points. The universal space of a simplicial group is free and
contractible, with the expected number of simplices for a discrete group. The homotopy fixed
points of a discrete set with an action of a discrete group are its fixed points: there are none
for the permutations of the booleans acting on the booleans, and the conjugation action of a group
has some. The underlying point of a homotopy fixed point is joined by an edge to each of its
translates; for a discrete group acting on a set the underlying points are the fixed points, the
central elements for the conjugation action, and for the trivial group the underlying point map is
an isomorphism. A homotopy fixed point is a structure on its underlying point: for the trivial
action of a discrete group on the nerve of a group, the homomorphisms between the two groups give
distinct homotopy fixed points over the only vertex of the nerve.
-/

namespace HigherCat.EquivariantSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

open homotopyFixedPoints (universalSpace)

universe u

/-! ### Equivariant mapping spaces -/

/-- The simplex of the mapping space attached to a map of simplicial sets is equivariant exactly
when the map is a map of module objects. -/
theorem ofNatTrans_mem_iff_isModHom (G P Y : SSet.{u}) [MonObj G] [ModObj G P] [ModObj G Y]
    (f : P ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    (Functor.HomObj.ofNatTrans f : ((ihom P).obj Y).obj n) ∈ (equivariantHom G P Y).obj n ↔
      IsModHom G f :=
  ofNatTrans_mem_equivariantHom_iff G P Y f n

/-- The simplex of the mapping space that corresponds to a map out of the product with a
standard simplex is equivariant exactly when that map commutes with the action, the monoid
acting on the first factor of the product. -/
theorem simplex_mem_iff_equivariant (G P Y : SSet.{u}) [MonObj G] [ModObj G P] [ModObj G Y]
    {n : ℕ} (φ : P ⊗ (Δ[n] : SSet.{u}) ⟶ Y) :
    (SSet.yonedaEquiv ((FunctorToTypes.functorHomEquiv P Δ[n] Y).symm φ) :
        ((ihom P).obj Y).obj (op ⦋n⦌)) ∈ (equivariantHom G P Y).obj (op ⦋n⦌) ↔
      (α_ G P Δ[n]).inv ≫ (ModObj.smul (M := G) (X := P)) ▷ Δ[n] ≫ φ =
        G ◁ φ ≫ ModObj.smul (M := G) (X := Y) :=
  ihomSimplex_mem_equivariantHom_iff G P Y φ

/-- For the trivial monoid every simplex of the mapping space is equivariant. -/
theorem trivial_monoid_eq_top (P Y : SSet.{u}) : equivariantHom (𝟙_ SSet.{u}) P Y = ⊤ :=
  equivariantHom_tensorUnit P Y

/-- For a discrete group acting on two sets, a function gives an equivariant simplex exactly
when it commutes with the action. -/
theorem discrete_map_mem_iff (Γ S T : Type u) [Group Γ] [MulAction Γ S] [MulAction Γ T]
    (f : S → T) (n : SimplexCategoryᵒᵖ) :
    (Functor.HomObj.ofNatTrans (discreteSSetMap f) :
        ((ihom (discreteSSet S)).obj (discreteSSet T)).obj n) ∈
        (equivariantHom (discreteSSet Γ) (discreteSSet S) (discreteSSet T)).obj n ↔
      ∀ (γ : Γ) (s : S), f (γ • s) = γ • f s :=
  (ofNatTrans_mem_equivariantHom_iff _ _ _ _ n).trans (isModHom_discreteSSetMap_iff Γ S T f)

/-- The pointed form of the source: for a group with a zero adjoined acting on two pointed sets,
the zero sending everything to the base point, a function gives an equivariant simplex exactly
when it preserves the base point and commutes with the elements of the group. -/
theorem pointed_map_mem_iff (Γ S T : Type u) [Group Γ] [Zero S] [Zero T]
    [MulActionWithZero (WithZero Γ) S] [MulActionWithZero (WithZero Γ) T]
    (f : S → T) (n : SimplexCategoryᵒᵖ) :
    (Functor.HomObj.ofNatTrans (discreteSSetMap f) :
        ((ihom (discreteSSet S)).obj (discreteSSet T)).obj n) ∈
        (equivariantHom (discreteSSet (WithZero Γ)) (discreteSSet S) (discreteSSet T)).obj n ↔
      f 0 = 0 ∧ ∀ (γ : Γ) (s : S), f ((γ : WithZero Γ) • s) = (γ : WithZero Γ) • f s := by
  rw [ofNatTrans_mem_equivariantHom_iff, isModHom_discreteSSetMap_iff]
  constructor
  · intro h
    refine ⟨?_, fun γ s => h γ s⟩
    have h0 := h 0 0
    rwa [zero_smul, zero_smul] at h0
  · rintro ⟨h0, h⟩ m s
    induction m using WithZero.recZeroCoe with
    | zero => rw [zero_smul, zero_smul, h0]
    | coe γ => exact h γ s

/-- Right multiplication by an element of a group with a zero adjoined is a pointed equivariant
map for the left multiplication. -/
theorem pointed_mul_right_mem (Γ : Type u) [Group Γ] (a : WithZero Γ) (n : SimplexCategoryᵒᵖ) :
    (Functor.HomObj.ofNatTrans (discreteSSetMap fun x : WithZero Γ => x * a) :
        ((ihom (discreteSSet (WithZero Γ))).obj (discreteSSet (WithZero Γ))).obj n) ∈
      (equivariantHom (discreteSSet (WithZero Γ)) (discreteSSet (WithZero Γ))
        (discreteSSet (WithZero Γ))).obj n :=
  (pointed_map_mem_iff Γ (WithZero Γ) (WithZero Γ) _ n).2
    ⟨zero_mul a, fun _ s => mul_assoc _ s a⟩

/-- Negation of booleans commutes with the permutations of the booleans. -/
theorem not_mem (n : SimplexCategoryᵒᵖ) :
    (Functor.HomObj.ofNatTrans (discreteSSetMap not) :
        ((ihom (discreteSSet Bool)).obj (discreteSSet Bool)).obj n) ∈
      (equivariantHom (discreteSSet (Equiv.Perm Bool)) (discreteSSet Bool)
        (discreteSSet Bool)).obj n :=
  (discrete_map_mem_iff (Equiv.Perm Bool) Bool Bool not n).2 fun γ s => by
    have h : γ (!s) ≠ γ s := γ.injective.ne (by cases s <;> decide)
    change (!(γ s)) = γ (!s)
    revert h
    cases γ (!s) <;> cases γ s <;> decide

/-- A constant function of booleans does not commute with the permutations of the booleans. -/
theorem const_true_not_mem (n : SimplexCategoryᵒᵖ) :
    (Functor.HomObj.ofNatTrans (discreteSSetMap fun _ : Bool => true) :
        ((ihom (discreteSSet Bool)).obj (discreteSSet Bool)).obj n) ∉
      (equivariantHom (discreteSSet (Equiv.Perm Bool)) (discreteSSet Bool)
        (discreteSSet Bool)).obj n := fun h =>
  absurd ((discrete_map_mem_iff (Equiv.Perm Bool) Bool Bool _ n).1 h (Equiv.swap true false) true)
    (by decide)

/-- The free orbit: evaluation at the unit is a bijection from the simplices of the equivariant
mapping space out of a simplicial monoid acting on itself by left multiplication to the simplices
of the target. -/
theorem regular_eval_bijective (G Y : SSet.{u}) [MonObj G] [ModObj G Y]
    (n : SimplexCategoryᵒᵖ) :
    letI := ModObj.regular G
    Function.Bijective
      fun a : (equivariantHom G G Y).obj n => a.1.app n (𝟙 n) (oneApp G n) :=
  equivariantHom_regular_eval_bijective G Y n

/-- Out of a point, with the trivial action, the equivariant maps are the fixed points: the
constant map at a vertex `y` gives an equivariant simplex exactly when the degeneracies of `y`
are fixed by all simplices of the monoid. -/
theorem point_const_mem_iff (G Y : SSet.{u}) [MonObj G] [ModObj G Y] (y : Y _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) :
    let _ : ModObj G (𝟙_ SSet.{u}) := Mod.scalarRestriction (toUnit G) (𝟙_ SSet.{u})
    (Functor.HomObj.ofNatTrans (SSet.const y) : ((ihom (𝟙_ SSet.{u})).obj Y).obj n) ∈
        (equivariantHom G (𝟙_ SSet.{u}) Y).obj n ↔
      ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c),
        smulApp G Y g (Y.map (c.unop.const ⦋0⦌ 0).op y) = Y.map (c.unop.const ⦋0⦌ 0).op y := by
  intro _
  exact ⟨fun h c g => (h c (SimplexCategory.const c.unop n.unop 0).op g PUnit.unit).symm,
    fun h c _ g _ => (h c g).symm⟩

/-! ### The universal space -/

/-- The action of a simplicial group on its universal space is free. -/
theorem universalSpace_action_free (G : SSet.{u}) [GrpObj G] {n : SimplexCategoryᵒᵖ}
    (g : G.obj n) (x : (universalSpace G).obj n)
    (h : smulApp G (universalSpace G) g x = x) : g = oneApp G n :=
  universalSpace_free G g x h

/-- The simplices of dimension zero of a simplicial group act simply transitively on the
vertices of its universal space. -/
theorem universalSpace_vertices_torsor (G : SSet.{u}) [GrpObj G]
    (x y : (universalSpace G) _⦋0⦌) :
    ∃! g : G _⦋0⦌, smulApp G (universalSpace G) g x = y :=
  universalSpace_vertex_transitive G x y

/-- The universal space of a simplicial monoid contracts simplicially onto a vertex. -/
theorem universalSpace_contractible (G : SSet.{u}) [MonObj G] :
    ∃ x : (universalSpace G) _⦋0⦌,
      Nonempty (SSet.Homotopy (𝟙 (universalSpace G)) (SSet.const x)) :=
  ⟨universalSpaceUnit G, ⟨universalSpaceHomotopy G⟩⟩

/-- The map from the universal space of a simplicial monoid to the point is a weak homotopy
equivalence. -/
theorem universalSpace_weakly_contractible (G : SSet.{u}) [MonObj G] :
    IsWeakEquivalence (toUnit (universalSpace G)) :=
  isWeakEquivalence_toUnit_universalSpace G

/-- The universal space of a discrete group has as many simplices of dimension `q` as there are
families of `q + 1` elements of the group. -/
theorem universalSpace_card (Γ : Type u) (n : SimplexCategoryᵒᵖ) :
    Nat.card ((universalSpace (discreteSSet Γ)).obj n) = Nat.card Γ ^ (n.unop.len + 1) :=
  natCard_universalSpace_discreteSSet Γ n

/-- A face of a simplex of the universal space omits one entry and takes the corresponding face
of the other entries. -/
theorem universalSpace_face (G : SSet.{u}) {q : ℕ} (i : Fin (q + 2))
    (x : (universalSpace G) _⦋q + 1⦌) (j : Fin (q + 1)) :
    (universalSpace G).δ i x j = G.δ i (x (i.succAbove j)) :=
  universalSpace_δ_apply G i x j

/-! ### Homotopy fixed points -/

/-- For a discrete group acting on a set, a simplex of the mapping space from the universal
space to the set underlies a simplex of the homotopy fixed points exactly when it is constant at
a fixed point of the action. -/
theorem discrete_mem_iff (Γ S : Type u) [Group Γ] [MulAction Γ S] {n : SimplexCategoryᵒᵖ}
    (a : ((ihom (universalSpace (discreteSSet Γ))).obj (discreteSSet S)).obj n) :
    (∃ x : (homotopyFixedPoints (discreteSSet Γ) (discreteSSet S)).obj n, x.1 = a) ↔
      ∃ s ∈ MulAction.fixedPoints Γ S, ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
        (x : (universalSpace (discreteSSet Γ)).obj c), discreteSSet.toPoint (a.app c b x) = s :=
  exists_homotopyFixedPoints_discreteSSet_iff Γ S a

/-- For a discrete group acting on a set, the homotopy fixed points have a simplex of a given
dimension exactly when the action has a fixed point. -/
theorem discrete_nonempty_iff (Γ S : Type u) [Group Γ] [MulAction Γ S]
    (n : SimplexCategoryᵒᵖ) :
    Nonempty ((homotopyFixedPoints (discreteSSet Γ) (discreteSSet S)).obj n) ↔
      (MulAction.fixedPoints Γ S).Nonempty :=
  nonempty_homotopyFixedPoints_discreteSSet_iff Γ S n

/-- The permutations of the booleans acting on the booleans have no homotopy fixed point. -/
theorem perm_bool_empty (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((homotopyFixedPoints (discreteSSet (Equiv.Perm Bool)) (discreteSSet Bool)).obj n) := by
  rw [← not_nonempty_iff, discrete_nonempty_iff]
  rintro ⟨b, hb⟩
  exact absurd (hb (Equiv.swap true false)) (by cases b <;> decide)

/-- The conjugation action of a group on itself has a homotopy fixed point. -/
theorem conj_nonempty (Γ : Type u) [Group Γ] (n : SimplexCategoryᵒᵖ) :
    Nonempty ((homotopyFixedPoints (discreteSSet (ConjAct Γ)) (discreteSSet Γ)).obj n) :=
  (discrete_nonempty_iff (ConjAct Γ) Γ n).2 ⟨1, fun g => ConjAct.smul_def g 1 ▸ by simp⟩

/-- The identity of the universal space is a homotopy fixed point of the universal space, on
whose simplices the group acts freely. -/
theorem id_universalSpace_mem (G : SSet.{u}) [GrpObj G] (n : SimplexCategoryᵒᵖ) :
    ∃ x : (homotopyFixedPoints G (universalSpace G)).obj n,
      x.1 = Functor.HomObj.ofNatTrans (𝟙 (universalSpace G)) :=
  exists_homotopyFixedPoints_universalSpace_eq_id G n

/-- Homotopy fixed points are not fixed points: for the permutations of the booleans no simplex
of the universal space is fixed by the transposition, whereas the universal space has homotopy
fixed points. -/
theorem universalSpace_perm_bool (n : SimplexCategoryᵒᵖ) :
    (∀ x : (universalSpace (discreteSSet (Equiv.Perm Bool))).obj n,
      smulApp (discreteSSet (Equiv.Perm Bool)) (universalSpace (discreteSSet (Equiv.Perm Bool)))
        (discreteSSet.ofPoint n (Equiv.swap true false)) x ≠ x) ∧
    Nonempty ((homotopyFixedPoints (discreteSSet (Equiv.Perm Bool))
      (universalSpace (discreteSSet (Equiv.Perm Bool)))).obj n) :=
  ⟨swap_smulApp_universalSpace_ne n, ⟨(id_universalSpace_mem _ n).choose⟩⟩

/-- A vertex whose degeneracies are fixed by all simplices of the group gives a constant
homotopy fixed point. -/
theorem const_mem_of_fixed (G Y : SSet.{u}) [GrpObj G] [ModObj G Y] (y : Y _⦋0⦌)
    (hy : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c),
      smulApp G Y g (Y.map (c.unop.const ⦋0⦌ 0).op y) = Y.map (c.unop.const ⦋0⦌ 0).op y)
    (n : SimplexCategoryᵒᵖ) :
    ∃ x : (homotopyFixedPoints G Y).obj n, x.1 = Functor.HomObj.ofNatTrans (SSet.const y) :=
  exists_homotopyFixedPoints_eq_const G Y y hy n

/-- The universal space of the trivial group is a point. -/
theorem universalSpace_trivial_group : IsIso (toUnit (universalSpace (𝟙_ SSet.{u}))) :=
  isIso_toUnit_universalSpace_tensorUnit

/-- For the trivial group every simplex of the mapping space out of the universal space, which
is a point, underlies a simplex of the homotopy fixed points. -/
theorem trivial_group_exists (Y : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (a : ((ihom (universalSpace (𝟙_ SSet.{u}))).obj Y).obj n) :
    ∃ x : (homotopyFixedPoints (𝟙_ SSet.{u}) Y).obj n, x.1 = a :=
  ⟨⟨a, fun _ _ _ _ => rfl⟩, rfl⟩

/-! ### The underlying point of a homotopy fixed point -/

/-- The underlying point of a constant homotopy fixed point is the degenerate simplex on its
value. -/
theorem forget_const (G Y : SSet.{u}) [GrpObj G] [ModObj G Y] (y : Y _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (a : (homotopyFixedPoints G Y).obj n)
    (ha : a.1 = Functor.HomObj.ofNatTrans (SSet.const y)) :
    (homotopyFixedPoints.forget G Y).app n a = Y.map (n.unop.const ⦋0⦌ 0).op y :=
  homotopyFixedPoints.forget_app_of_eq_const G Y y n a ha

/-- The underlying point of the identity of the universal space is the family of unit
simplices. -/
theorem forget_id_universalSpace (G : SSet.{u}) [GrpObj G] (n : SimplexCategoryᵒᵖ)
    (a : (homotopyFixedPoints G (universalSpace G)).obj n)
    (ha : a.1 = Functor.HomObj.ofNatTrans (𝟙 (universalSpace G))) :
    (homotopyFixedPoints.forget G (universalSpace G)).app n a = fun _ => oneApp G n :=
  homotopyFixedPoints.forget_app_of_eq_id G n a ha

/-- The underlying point of a homotopy fixed point need not be a fixed point: for the permutations
of the booleans acting on their universal space, the unit family underlies a homotopy fixed point,
the identity, and is moved by the transposition. -/
theorem exists_forget_not_fixed (n : SimplexCategoryᵒᵖ) :
    ∃ a : (homotopyFixedPoints (discreteSSet (Equiv.Perm Bool))
        (universalSpace (discreteSSet (Equiv.Perm Bool)))).obj n,
      smulApp (discreteSSet (Equiv.Perm Bool)) (universalSpace (discreteSSet (Equiv.Perm Bool)))
          (discreteSSet.ofPoint n (Equiv.swap true false))
          ((homotopyFixedPoints.forget _ (universalSpace _)).app n a) ≠
        (homotopyFixedPoints.forget _ (universalSpace _)).app n a :=
  ⟨(id_universalSpace_mem _ n).choose, (universalSpace_perm_bool n).1 _⟩

/-- The choice of the unit vertex is harmless: the evaluation at another vertex of the universal
space is the translate of the underlying point by the entry of that vertex. -/
theorem evalAt_eq_smul_forget (G Y : SSet.{u}) [GrpObj G] [ModObj G Y]
    (x : (universalSpace G) _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (a : (homotopyFixedPoints G Y).obj n) :
    (homotopyFixedPoints.evalAt G Y x).app n a =
      smulApp G Y (G.map (n.unop.const ⦋0⦌ 0).op (x 0))
        ((homotopyFixedPoints.forget G Y).app n a) :=
  homotopyFixedPoints.evalAt_app_eq_smulApp_forget G Y x n a

/-- The underlying point of a homotopy fixed point is fixed up to homotopy: it is joined by an
edge to its translate by any vertex of the group. -/
theorem forget_edge (G Y : SSet.{u}) [GrpObj G] [ModObj G Y]
    (a : (homotopyFixedPoints G Y) _⦋0⦌) (g : G _⦋0⦌) :
    ∃ e : Y _⦋1⦌, Y.δ 1 e = (homotopyFixedPoints.forget G Y).app _ a ∧
      Y.δ 0 e = smulApp G Y g ((homotopyFixedPoints.forget G Y).app _ a) :=
  homotopyFixedPoints.exists_edge_forget_smulApp G Y a g

/-- For a discrete group acting on a set, a homotopy fixed point is determined by its underlying
point. -/
theorem discrete_forget_injective (Γ S : Type u) [Group Γ] [MulAction Γ S]
    (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((homotopyFixedPoints.forget (discreteSSet Γ) (discreteSSet S)).app n) :=
  homotopyFixedPoints.forget_discreteSSet_injective Γ S n

/-- For a discrete group acting on a set, the underlying points of the homotopy fixed points are
the fixed points of the action. -/
theorem discrete_forget_range (Γ S : Type u) [Group Γ] [MulAction Γ S]
    (n : SimplexCategoryᵒᵖ) :
    Set.range (fun a : (homotopyFixedPoints (discreteSSet Γ) (discreteSSet S)).obj n =>
      discreteSSet.toPoint
        ((homotopyFixedPoints.forget (discreteSSet Γ) (discreteSSet S)).app n a)) =
      MulAction.fixedPoints Γ S :=
  homotopyFixedPoints.range_forget_discreteSSet Γ S n

/-- For the conjugation action of a group on itself, the underlying points of the homotopy fixed
points are the central elements. -/
theorem conj_forget_range (Γ : Type u) [Group Γ] (n : SimplexCategoryᵒᵖ) :
    Set.range (fun a : (homotopyFixedPoints (discreteSSet (ConjAct Γ)) (discreteSSet Γ)).obj n =>
      discreteSSet.toPoint
        ((homotopyFixedPoints.forget (discreteSSet (ConjAct Γ)) (discreteSSet Γ)).app n a)) =
      Subgroup.center Γ :=
  (discrete_forget_range (ConjAct Γ) Γ n).trans ConjAct.fixedPoints_eq_center

/-- A transposition of three letters is not the underlying point of a homotopy fixed point of
the conjugation action of the permutations of three letters. -/
theorem conj_perm_swap_ne_forget (n : SimplexCategoryᵒᵖ)
    (a : (homotopyFixedPoints (discreteSSet (ConjAct (Equiv.Perm (Fin 3))))
      (discreteSSet (Equiv.Perm (Fin 3)))).obj n) :
    discreteSSet.toPoint ((homotopyFixedPoints.forget (discreteSSet (ConjAct (Equiv.Perm (Fin 3))))
      (discreteSSet (Equiv.Perm (Fin 3)))).app n a) ≠ Equiv.swap 0 1 := by
  intro h
  have hc : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.center (Equiv.Perm (Fin 3)) := by
    have := (conj_forget_range (Equiv.Perm (Fin 3)) n).subset ⟨a, h⟩
    exact this
  exact absurd (Subgroup.mem_center_iff.1 hc (Equiv.swap 1 2)) (by decide)

/-- For the trivial group the underlying point map is an isomorphism. -/
theorem trivial_group_forget_isIso (Y : SSet.{u}) :
    IsIso (homotopyFixedPoints.forget (𝟙_ SSet.{u}) Y) :=
  homotopyFixedPoints.isIso_forget_tensorUnit Y

/-- For the trivial action of a simplicial group, obtained by restriction of scalars along the
map to the trivial group, every vertex is the underlying point of a homotopy fixed point: the
constant one. -/
theorem trivial_action_forget_surjective (G Y : SSet.{u}) [GrpObj G] :
    let _ : ModObj G Y := Mod.scalarRestriction (toUnit G) Y
    Function.Surjective ((homotopyFixedPoints.forget G Y).app (op ⦋0⦌)) := by
  intro _ y
  obtain ⟨a, ha⟩ := const_mem_of_fixed G Y y (fun _ _ => rfl) (op ⦋0⦌)
  refine ⟨a, (forget_const G Y y _ a ha).trans ?_⟩
  rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌)]
  exact Functor.map_id_apply Y (op ⦋0⦌) y

/-- A homotopy fixed point is a structure on its underlying point, not a property of it: for
the trivial action of a discrete group on the nerve of a group, the homomorphisms between the
two groups give distinct homotopy fixed points, all with the same underlying point. -/
theorem nerve_trivial_action_homs (Γ Λ : Type u) [Group Γ] [Group Λ] :
    let _ : ModObj (discreteSSet Γ) (nerve (SingleObj Λ)) :=
      Mod.scalarRestriction (toUnit (discreteSSet Γ)) (nerve (SingleObj Λ))
    ∃ a : (Γ →* Λ) → (homotopyFixedPoints (discreteSSet Γ) (nerve (SingleObj Λ))) _⦋0⦌,
      Function.Injective a ∧ ∀ φ ψ,
        (homotopyFixedPoints.forget (discreteSSet Γ) (nerve (SingleObj Λ))).app _ (a φ) =
          (homotopyFixedPoints.forget (discreteSSet Γ) (nerve (SingleObj Λ))).app _ (a ψ) :=
  homotopyFixedPoints.exists_injective_monoidHom_nerve Γ Λ

/-- The underlying point map is not injective in general: it is not for the trivial action of
a discrete group with more than one element on its own nerve. -/
theorem nerve_trivial_action_forget_not_injective (Γ : Type u) [Group Γ] [Nontrivial Γ] :
    let _ : ModObj (discreteSSet Γ) (nerve (SingleObj Γ)) :=
      Mod.scalarRestriction (toUnit (discreteSSet Γ)) (nerve (SingleObj Γ))
    ¬ Function.Injective
      ((homotopyFixedPoints.forget (discreteSSet Γ) (nerve (SingleObj Γ))).app (op ⦋0⦌)) :=
  homotopyFixedPoints.forget_nerve_not_injective Γ

end HigherCat.EquivariantSanity
