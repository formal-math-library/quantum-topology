import Canon.InfinityCat.TensorColimits
import Canon.InfinityCat.Cofinal
import Canon.Lemmas.InfinityCat.TypeFamiliesColimits
import Canon.InfinityCat.Models.TypeProductsColimits
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.EmptyColimit
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.OrderCollage
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TensorColimitsComm
import Canon.Lemmas.InfinityCat.TensorColimitsOneObject

/-!
# Tests for fibrations over infinity-operads compatible with colimits

Over the identity of `N(Fin_*)`, the commutative infinity-operad, the notion is the one for
symmetric monoidal infinity-categories: the underlying infinity-category has the colimits and
the `n`-fold tensor products preserve them in each variable
(`isCompatibleWithColimitsOfShape_commutative_iff`); the examples after the first three
sections are over this base.
Over an arbitrary base, the identity fibration, whose fibres are points, is compatible with
all colimits (`isCompatibleWithColimitsOfShape_id_of_base`).  Over the base with the single
object `{*, 1}` and no operation but its identity, the nerve of a category is compatible with
the colimits of a shape exactly when the category has them
(`isCompatibleWithColimitsOfShape_oneObject_iff`): the operation with one variable exists
there (`isTensorFunctor_oneObject_id`), and its functors are the nerves of the functors
naturally isomorphic to the identity (`isTensorFunctor_oneObject_iff`).  So the truth values
are compatible with all colimits over that base, and a category with two objects and no
morphism between them is not compatible with the colimit of the empty diagram.  Over the
arrow `0 ≤ 1`, a base with two objects whose operations are the two identities and the
arrow, the collage of a monotone map `φ : A → B` of preorders is compatible with the colimits
of a shape exactly when `A` and `B` have them and `φ` preserves them
(`isCompatibleWithColimitsOfShape_orderCollage_iff`).  There the arrow lies over `ρ^0`
without being coCartesian, and as an edge to a variable it would give a functor that does not
preserve the initial object although the operations do
(`exists_isTensorFunctor_orderCollage_squash_and_not_preservesColimitsOfShape`).

In every symmetric monoidal infinity-category the tensor functors exist: for every `n`, every
variable and every choice of objects for the other variables there is an `n`-fold tensor
product in that variable, so the clause of compatibility with colimits on tensor products is
never empty.

In the symmetric monoidal infinity-category of truth values, where the tensor product is the
disjunction, the `n`-fold tensor products in one variable are the maps sending `c` to the
disjunction of `c` and the fixed truth values; every diagram has a colimit there, and the
symmetric monoidal infinity-category is compatible with `K`-indexed colimits exactly when `K`
has a vertex: a disjunction with a fixed truth value commutes with nonempty disjunctions but
not with the empty one.  For the nerve of the category of elements of a functor `F` from
pointed finite sets to sets, the `n`-fold tensor products in one variable send the object
given by `c` to the image under the fold map of an element with the prescribed coordinates;
for the functor of a commutative monoid this is the product of `c` and the fixed elements.
Such a nerve has a discrete underlying infinity-category, so for a simplicial set `K` without
vertices it is compatible with `K`-indexed colimits only when the underlying infinity-category
is a point: otherwise the empty diagram has no colimit.  For sets with disjoint union, the
nerve of finite families of types, every tensor functor is the disjoint union with a fixed
set, and the symmetric monoidal infinity-category is compatible with `K`-indexed colimits
exactly when `K` is connected: so it is compatible with sifted colimits, and not with the
colimits indexed by two points, with which truth values are compatible.  For sets with the
cartesian product, the nerve of finite families of types with the morphisms of the cartesian
product, every tensor functor is the product with a fixed set, and the symmetric monoidal
infinity-category is compatible with the colimits of every shape: the underlying
infinity-category is the same as for the disjoint union, the tensor product decides.
-/

namespace InfinityCat

namespace PropFam

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

/-- The functor inserting a proposition at the place `i` of a family of `n` propositions whose
other members are the fixed propositions `v j`. -/
def insertFunctor {n : ℕ} (i : Fin n) (v : {j : Fin n // j ≠ i} → Prop) :
    Fibre.{w} 1 ⥤ Fibre.{w} n where
  obj q := ⟨fun a => if h : a = i then q.mem 0 else v ⟨a, h⟩⟩
  map f := ⟨fun a => by
    by_cases h : a = i
    · simpa only [dif_pos h] using f.down 0
    · simp only [dif_neg h]
      exact id⟩

/-- The map from the underlying infinity-category of truth values to the fibre over
`{*, 1, …, n}` inserting a truth value at the place `i` of a family whose other members are
the fixed propositions `v j`. -/
noncomputable def insertMap {n : ℕ} (i : Fin n) (v : {j : Fin n // j ≠ i} → Prop) :
    (underlying proj.{w} : SSet.{w}) ⟶ (fibre proj.{w} (NFin.pt n) : SSet.{w}) :=
  (fibreIso 1).inv ≫ nerveMap (insertFunctor i v) ≫ (fibreIso n).hom

/-- The inserting map sends a truth value `c` to the family with `c` at the place `i` and the
fixed propositions at the other places. -/
theorem nerveEquiv_insertMap_app {n : ℕ} (i : Fin n) (v : {j : Fin n // j ≠ i} → Prop)
    (c : (underlying proj.{w} : SSet.{w}) _⦋0⦌) :
    nerveEquiv ((insertMap.{w} i v).app _ c).1 =
      PropFam.of fun a => if h : a = i then val c else v ⟨a, h⟩ := by
  have hc : val c ↔ (nerveEquiv ((fibreIso.{w} 1).inv.app _ c)).mem 0 := by
    have h := nerveEquiv_fibreIso_hom_app ((fibreIso.{w} 1).inv.app _ c)
    have h' : (fibreIso.{w} 1).hom.app _ ((fibreIso.{w} 1).inv.app _ c) = c :=
      congrArg (fun φ : (underlying proj.{w} : SSet.{w}) ⟶ underlying proj.{w} => φ.app _ c)
        (fibreIso.{w} 1).inv_hom_id
    rw [h'] at h
    exact val_iff_of_nerveEquiv_eq h
  refine (nerveEquiv_fibreIso_hom_app _).trans ?_
  change PropFam.of (fun a => if h : a = i then
    (nerveEquiv ((fibreIso.{w} 1).inv.app _ c)).mem 0 else v ⟨a, h⟩) = _
  rw [propext hc]

end PropFam

namespace TensorColimitsSanity

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite PropFam

/-! ### The commutative infinity-operad and arbitrary bases -/

/-- Over the identity of `N(Fin_*)`, the commutative infinity-operad, a map
`p : C ⟶ N(Fin_*)` is compatible with `K`-indexed colimits exactly when its underlying
infinity-category admits `K`-indexed colimits and, for every `n`, every `n`-fold tensor
product in one variable, the others being fixed, preserves `K`-indexed colimits: the only
object is `{*, 1}` and the only operation with `n` variables is the edge from
`{*, 1, …, n}` to `{*, 1}` sending every point other than the base point to `1`, with the
edges `ρ^j` as coordinates. -/
theorem isCompatibleWithColimitsOfShape_commutative_iff {C : SSet.{u}} (K : SSet.{u})
    (p : C ⟶ NFin.{u}) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) p ↔
      HasColimitsOfShape K (underlying p : SSet.{u}) ∧
        ∀ (n : ℕ) (i : Fin n) (V : {j : Fin n // j ≠ i} → (underlying p : SSet.{u}) _⦋0⦌)
          (G : (underlying p : SSet.{u}) ⟶ underlying p),
          IsCompatibleWithColimitsOfShape.IsTensorFunctor p (NFin.rho n) (NFin.fold n) i V G →
            PreservesColimitsOfShape K G :=
  isCompatibleWithColimitsOfShape_id_iff K p

/-- Over an arbitrary base `r : O ⟶ N(Fin_*)`, the identity of `O` is compatible with
`K`-indexed colimits for every `K`: each of its fibres is a point, which has all colimits,
and every map between points preserves them. -/
theorem isCompatibleWithColimitsOfShape_id_of_base (K : SSet.{u}) {O : SSet.{u}}
    (r : O ⟶ NFin.{u}) : IsCompatibleWithColimitsOfShape K r (𝟙 O) := by
  have hC : ∀ (Y : O _⦋0⦌) (Z : SSet.{u}) (f g : Z ⟶ (fibre (𝟙 O) Y : SSet.{u})), f = g :=
    fun Y Z f g => by
      ext Δ k
      exact Subtype.ext (eq_of_mem_ofSimplex_vertex Y (f.app Δ k).2 (g.app Δ k).2)
  refine ⟨fun Y _ p => ?_, fun n Xs Y X e f _ _ i V G _ h x _ =>
    isColimitCocone_of_subsingleton_hom (hC Y) _ _⟩
  have hY : Y ∈ (fibre (𝟙 O) Y).obj (op ⦋0⦌) := Subcomplex.mem_ofSimplex_obj Y
  exact ⟨const ⟨Y, hY⟩, ⟨Y, hY⟩, hC Y _ _ _, isColimitCocone_of_subsingleton_hom (hC Y) _ _⟩

/-! ### The base with one object and its identity -/

/-- Over the base with the single object `{*, 1}` and no operation but its identity, the nerve
of the category with one object and one morphism mapped to the nerve of pointed finite sets by
the constant map at `{*, 1}`, the nerve of a category `D` is compatible with colimits indexed
by the nerve of `J` exactly when `D` admits colimits indexed by `J`: here the fibre is the
nerve of `D` itself, and no operation with `n ≠ 1` variables exists. -/
theorem isCompatibleWithColimitsOfShape_oneObject_iff {J D : Type u} [Category.{u} J]
    [Category.{u} D] (P : D ⥤ Discrete PUnit.{u + 1}) :
    IsCompatibleWithColimitsOfShape (nerve J)
        (const (NFin.pt 1) : nerve (Discrete PUnit.{u + 1}) ⟶ NFin.{u}) (nerveMap P) ↔
      Limits.HasColimitsOfShape J D :=
  OneObjectBase.isCompatibleWithColimitsOfShape_iff P

/-- Over that base the operation with one variable exists: the degenerate edge at a vertex
lies over the edge `ρ^0` from `{*, 1}` to `{*, 1}`, which is also the edge sending `1` to `1`,
and is coCartesian for the map to the nerve of pointed finite sets; the identity of the fibre
is a functor of this operation in its variable. -/
theorem isTensorFunctor_oneObject_id {D : Type} [Category.{0} D] (P : D ⥤ Discrete PUnit.{1})
    (v : (nerve (Discrete PUnit.{1})) _⦋0⦌) :
    (∀ j, (const (NFin.pt 1) : nerve (Discrete PUnit.{1}) ⟶ NFin.{0}).app _ (Edge.id v).edge =
        (NFin.rho 1 j).edge ∧
      IsCoCartesianEdge (const (NFin.pt 1) : nerve (Discrete PUnit.{1}) ⟶ NFin.{0})
        (Edge.id v).edge) ∧
      (const (NFin.pt 1) : nerve (Discrete PUnit.{1}) ⟶ NFin.{0}).app _ (Edge.id v).edge =
        (NFin.fold 1).edge ∧
      ∀ i V, IsCompatibleWithColimitsOfShape.IsTensorFunctor (nerveMap P)
        (fun _ : Fin 1 => Edge.id v) (Edge.id v) i V (𝟙 _) := by
  refine ⟨fun j => ⟨OneObjectBase.const_app_edge_eq_rho _ j,
    OneObjectBase.isCoCartesianEdge_const _⟩, OneObjectBase.const_app_edge_eq_fold _,
    fun i V => (OneObjectBase.isTensorFunctor_iff P (X := fun _ => v) (fun _ => Edge.id v)
      (Edge.id v) i V (𝟙 _)).2 ⟨𝟭 D, ⟨Iso.refl _⟩, ?_⟩⟩
  have h : nerveMap (𝟭 D) = 𝟙 (nerve D) := by
    ext Δ x
    rfl
  rw [h, Category.id_comp, Iso.inv_hom_id]

/-- Over that base the functors of an operation with one variable, in that variable, are the
nerves of the functors naturally isomorphic to the identity of `D`. -/
theorem isTensorFunctor_oneObject_iff {D : Type} [Category.{0} D]
    (P : D ⥤ Discrete PUnit.{1}) {Xs Y : (nerve (Discrete PUnit.{1})) _⦋0⦌}
    {X : Fin 1 → (nerve (Discrete PUnit.{1})) _⦋0⦌} (e : ∀ j, Edge Xs (X j)) (f : Edge Xs Y)
    (i : Fin 1) (V : ∀ j : {j : Fin 1 // j ≠ i}, (fibre (nerveMap P) (X j) : SSet.{0}) _⦋0⦌)
    (G : (fibre (nerveMap P) (X i) : SSet.{0}) ⟶ fibre (nerveMap P) Y) :
    IsCompatibleWithColimitsOfShape.IsTensorFunctor (nerveMap P) e f i V G ↔
      ∃ Φ : D ⥤ D, Nonempty (Φ ≅ 𝟭 D) ∧
        G = (OneObjectBase.fibreIso P (X i)).inv ≫ nerveMap Φ ≫
          (OneObjectBase.fibreIso P Y).hom :=
  OneObjectBase.isTensorFunctor_iff P e f i V G

/-- The truth values, as a category, over the base with one object and its identity are
compatible with all colimits, the empty one included: without the disjunction as an operation
nothing has to commute with the colimits. -/
theorem isCompatibleWithColimitsOfShape_oneObject_prop (J : Type) [Category.{0} J]
    (P : Prop ⥤ Discrete PUnit.{1}) :
    IsCompatibleWithColimitsOfShape (nerve J)
      (const (NFin.pt 1) : nerve (Discrete PUnit.{1}) ⟶ NFin.{0}) (nerveMap P) :=
  (isCompatibleWithColimitsOfShape_oneObject_iff P).2 inferInstance

/-- A category with two objects and no morphism between them, over the base with one object
and its identity, is not compatible with the colimit of the empty diagram: it has no initial
object. -/
theorem not_isCompatibleWithColimitsOfShape_oneObject_discrete_bool
    (P : Discrete Bool ⥤ Discrete PUnit.{1}) :
    ¬IsCompatibleWithColimitsOfShape (nerve (Discrete PEmpty.{1}))
      (const (NFin.pt 1) : nerve (Discrete PUnit.{1}) ⟶ NFin.{0}) (nerveMap P) := by
  intro h
  have : Limits.HasInitial (Discrete Bool) := (isCompatibleWithColimitsOfShape_oneObject_iff P).1 h
  have h1 := Discrete.eq_of_hom (Limits.initial.to (Discrete.mk true))
  have h2 := Discrete.eq_of_hom (Limits.initial.to (Discrete.mk false))
  exact Bool.noConfusion (h1.symm.trans h2)

/-! ### The arrow as a base with two objects -/

/-- Over the arrow `0 ≤ 1`, mapped to the nerve of pointed finite sets by the constant map at
`{*, 1}`, a base with two objects whose operations are the two identities and the arrow, each
in one variable, the collage of a monotone map `φ : A → B` of preorders, given as a functor,
is compatible with colimits indexed by the nerve of `J` exactly when `A` and `B` admit
colimits indexed by `J` and `φ` preserves them.  The collage is the disjoint union of `A` and
`B` with the orders of `A` and `B` and `a ≤ b` when `φ a ≤ b`, mapped to the arrow by `0` on
`A` and `1` on `B`: the fibres are the nerves of `A` and `B`, and the functors of the three
operations are naturally isomorphic to the identity of `A`, to `φ` and to the identity of
`B`.  Only the identity edges of the arrow are coCartesian for the constant map, so the
variable of an operation is its source. -/
theorem isCompatibleWithColimitsOfShape_orderCollage_iff {J A B : Type} [Category.{0} J]
    [Preorder A] [Preorder B] (φ : A ⥤ B) :
    IsCompatibleWithColimitsOfShape (nerve J) (const (NFin.pt 1) : nerve (Fin 2) ⟶ NFin.{0})
        (nerveMap (OrderCollage.proj φ)) ↔
      Limits.HasColimitsOfShape J A ∧ Limits.HasColimitsOfShape J B ∧
        Limits.PreservesColimitsOfShape J φ := by
  constructor
  · intro h
    refine ⟨hasColimitsOfShape_nerve_nerve_iff.1
        ((h.1 (nerveEquiv.symm (0 : Fin 2)) rfl).of_iso (OrderCollage.fibreIsoZero φ).symm),
      hasColimitsOfShape_nerve_nerve_iff.1
        ((h.1 (nerveEquiv.symm (1 : Fin 2)) rfl).of_iso (OrderCollage.fibreIsoOne φ).symm), ?_⟩
    have g : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le _)
    have h1 := h.2 1 _ _ (fun _ => nerveEquiv.symm (0 : Fin 2))
      (fun _ => nerve.edgeMk (𝟙 (0 : Fin 2))) (nerve.edgeMk g)
      (fun j => ⟨OrderCollage.const_pt_one_app_eq_rho _ j,
        (OrderCollage.isCoCartesianEdge_const_pt_one_mk₁_iff (𝟙 (0 : Fin 2))).2 rfl⟩)
      (OrderCollage.const_pt_one_app_eq_fold _) 0 (fun j => absurd (Subsingleton.elim _ _) j.2)
      ((OrderCollage.fibreIsoZero φ).inv ≫ nerveMap φ ≫
        (OrderCollage.fibreIsoOne φ).hom)
      ⟨fun _ => 𝟙 _, _, 𝟙 _, fun _ => OrderCollage.isAssociatedFunctor_id_zero φ,
        OrderCollage.isAssociatedFunctor_arrow φ g, (Category.id_comp _).symm,
        by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _,
        fun j => absurd (Subsingleton.elim _ _) j.2⟩
    have h2 := PreservesColimitsOfShape.iso_comp_iso (OrderCollage.fibreIsoZero φ)
      (OrderCollage.fibreIsoOne φ).symm h1
    have h3 : (OrderCollage.fibreIsoZero φ).hom ≫ ((OrderCollage.fibreIsoZero φ).inv ≫
        nerveMap φ ≫ (OrderCollage.fibreIsoOne φ).hom) ≫
          (OrderCollage.fibreIsoOne φ).symm.hom = nerveMap φ := by
      simp
    rw [h3] at h2
    exact (preservesColimitsOfShape_nerve_nerveMap_iff _).1 h2
  · rintro ⟨HA, HB, Hφ⟩
    refine ⟨fun Y _ => ?_, fun n Xs Y X e f he hf i V G hG => ?_⟩
    · obtain ⟨a, rfl⟩ : ∃ a, Y = nerveEquiv.symm a :=
        ⟨nerveEquiv Y, (Equiv.symm_apply_apply _ _).symm⟩
      have key : ∀ a : Fin 2, HasColimitsOfShape (nerve J)
          (fibre (nerveMap (OrderCollage.proj φ)) (nerveEquiv.symm a) : SSet.{0}) :=
        Fin.forall_fin_two.2
          ⟨(hasColimitsOfShape_nerve_nerve_iff.2 HA).of_iso (OrderCollage.fibreIsoZero φ),
            (hasColimitsOfShape_nerve_nerve_iff.2 HB).of_iso (OrderCollage.fibreIsoOne φ)⟩
      exact key a
    · obtain rfl := OrderCollage.eq_one_of_const_pt_one_app_eq_fold _ hf
      obtain ⟨F, T, L, hF, hT, rfl, hi, -⟩ := hG
      exact OrderCollage.preservesColimitsOfShape_comp_of_isAssociatedFunctor φ Hφ (e i) f
        (he i).2 (hF i) hT hi

/-- The collage of the monotone map from `{0 < 1 < 2}` to `{0 < 1}` that sends `0` and `1`
to `0` and `2` to `1` is, over the arrow, compatible with the colimit of the empty diagram:
both orders have a least element and the map preserves it. -/
theorem isCompatibleWithColimitsOfShape_orderCollage_squash :
    IsCompatibleWithColimitsOfShape (nerve (Discrete PEmpty.{1}))
      (const (NFin.pt 1) : nerve (Fin 2) ⟶ NFin.{0})
      (nerveMap (OrderCollage.proj OrderCollage.squash)) :=
  (isCompatibleWithColimitsOfShape_orderCollage_iff OrderCollage.squash).2
    ⟨Limits.isInitialBot.hasInitial, Limits.isInitialBot.hasInitial,
      OrderCollage.preservesColimitsOfShape_squash⟩

/-- The collage of the monotone map from `{0 < 1}` to `{0 < 1 < 2}` that sends `0` to `1`
and `1` to `2` is, over the arrow, not compatible with the colimit of the empty diagram: both
orders have a least element, but the map does not preserve it. -/
theorem not_isCompatibleWithColimitsOfShape_orderCollage_shift :
    ¬IsCompatibleWithColimitsOfShape (nerve (Discrete PEmpty.{1}))
      (const (NFin.pt 1) : nerve (Fin 2) ⟶ NFin.{0})
      (nerveMap (OrderCollage.proj OrderCollage.shift)) := fun h =>
  OrderCollage.not_preservesColimitsOfShape_shift
    ((isCompatibleWithColimitsOfShape_orderCollage_iff OrderCollage.shift).1 h).2.2

/-- Why the edges to the variables have to be coCartesian.  The edge of the arrow lies over
the edge `ρ^0` from `{*, 1}` to `{*, 1}` but is not coCartesian for the constant map.  Taken
as the edge to the variable of the identity of `0`, an operation in one variable, the arrow
would give, for the collage of the map from `{0 < 1 < 2}` to `{0 < 1}` above, a functor in
one variable from the fibre over `1` to the fibre over `0` that does not preserve the colimit
of the empty diagram, the nerve of the section `0 ↦ 1`, `1 ↦ 2`; the collage is compatible
with that colimit all the same. -/
theorem exists_isTensorFunctor_orderCollage_squash_and_not_preservesColimitsOfShape
    (g : (0 : Fin 2) ⟶ 1)
    (V : ∀ _ : {j : Fin 1 // j ≠ 0},
      (fibre (nerveMap (OrderCollage.proj OrderCollage.squash))
        (nerveEquiv.symm (1 : Fin 2)) : SSet.{0}) _⦋0⦌) :
    (const (NFin.pt 1) : nerve (Fin 2) ⟶ NFin.{0}).app _ (nerve.edgeMk g).edge =
        (NFin.rho 1 0).edge ∧
      ¬IsCoCartesianEdge (const (NFin.pt 1) : nerve (Fin 2) ⟶ NFin.{0}) (nerve.edgeMk g).edge ∧
      ∃ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor
          (nerveMap (OrderCollage.proj OrderCollage.squash)) (fun _ : Fin 1 => nerve.edgeMk g)
          (nerve.edgeMk (𝟙 (0 : Fin 2))) 0 V G ∧
        ¬PreservesColimitsOfShape (nerve (Discrete PEmpty.{1})) G := by
  obtain ⟨F, T, L, hF, hT, hL, hG⟩ := OrderCollage.exists_not_preservesColimitsOfShape_squash g
  exact ⟨OrderCollage.const_pt_one_app_eq_rho _ 0,
    fun h => absurd ((OrderCollage.isCoCartesianEdge_const_pt_one_mk₁_iff g).1 h) (by decide),
    L ≫ T,
    ⟨fun _ => F, T, L, fun _ => hF, hT, rfl, hL, fun j => absurd (Subsingleton.elim _ _) j.2⟩,
    hG⟩

/-! ### Every symmetric monoidal infinity-category -/

/-- In a symmetric monoidal infinity-category the tensor functors exist: for every `n`, every
variable `i` and every choice of objects for the other variables there is an `n`-fold tensor
product in the `i`-th variable.  It is the composite of the map with the prescribed
coordinates, an inverse of the equivalence of the Segal condition, and a functor associated
to the map sending every point other than the base point to `1`. -/
theorem exists_isTensorFunctor {C : SSet.{u}} (p : C ⟶ NFin.{u}) [IsSymmetricMonoidal p]
    (n : ℕ) (i : Fin n) (V : {j : Fin n // j ≠ i} → (underlying p : SSet.{u}) _⦋0⦌) :
    ∃ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor p (NFin.rho n) (NFin.fold n) i V G := by
  obtain ⟨F, hF, -, -, E, -, hE⟩ := IsSymmetricMonoidal.segal (p := p) n
  obtain ⟨T, hT⟩ := (IsSymmetricMonoidal.isCoCartesianFibration
    (p := p)).exists_isAssociatedFunctor (NFin.fold n)
  let M : (underlying p : SSet.{u}) ⟶
      ∏ᶜ fun _ : Fin n => (fibre p (NFin.pt 1) : SSet.{u}) :=
    Limits.Pi.lift fun j => if h : j = i then 𝟙 _ else const (V ⟨j, h⟩)
  have key : ∀ j, AreNaturallyEquivalent ((M ≫ E) ≫ F j) (M ≫ Limits.Pi.π _ j) := fun j => by
    have := (hE.comp_left M).comp_right (Limits.Pi.π _ j)
    simpa [Category.assoc] using this
  refine ⟨(M ≫ E) ≫ T, F, T, M ≫ E, hF, hT, rfl, ?_, fun j => ?_⟩
  · have := key i
    simpa [M] using this
  · have := key j.1
    simpa [M, j.2] using this

/-- In a symmetric monoidal infinity-category that is compatible with `K`-indexed colimits,
every `n`-fold tensor product with all variables but one fixed is given by a functor that
preserves `K`-indexed colimits: the clause on tensor products is never empty. -/
theorem IsCompatibleWithColimitsOfShape.exists_isTensorFunctor_and_preservesColimitsOfShape
    {C : SSet.{u}} {p : C ⟶ NFin.{u}} [IsSymmetricMonoidal p] {K : SSet.{u}}
    (h : IsCompatibleWithColimitsOfShape K (𝟙 _) p) (n : ℕ) (i : Fin n)
    (V : {j : Fin n // j ≠ i} → (underlying p : SSet.{u}) _⦋0⦌) :
    ∃ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor p (NFin.rho n) (NFin.fold n) i V G ∧
      PreservesColimitsOfShape K G := by
  obtain ⟨G, hG⟩ := exists_isTensorFunctor p n i V
  exact ⟨G, hG, ((isCompatibleWithColimitsOfShape_commutative_iff K p).1 h).2 n i V G hG⟩

/-! ### The truth values, with disjunction as tensor product -/

/-- The pushforward of a family of propositions along the fold map is the disjunction of its
members. -/
theorem push_fold (n : ℕ) (q : Fin n → Prop) (b : Fin 1) :
    push (FinPtd.fold.{w} n) q b ↔ ∃ a, q a := by
  obtain rfl : b = 0 := Subsingleton.elim _ _
  exact ⟨fun ⟨a, _, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, rfl, ha⟩⟩

/-- In the symmetric monoidal infinity-category of truth values, a map is an `n`-fold tensor
product in the `i`-th variable, the other variables being fixed at `V j`, exactly when it sends
each truth value `c` to the disjunction of `c` and the truth values `V j`. -/
theorem isTensorFunctor_proj_iff (n : ℕ) (i : Fin n)
    (V : {j : Fin n // j ≠ i} → (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌)
    (G : (underlying PropFam.proj.{w} : SSet.{w}) ⟶ underlying PropFam.proj.{w}) :
    IsCompatibleWithColimitsOfShape.IsTensorFunctor PropFam.proj.{w} (NFin.rho n)
        (NFin.fold n) i V G ↔
      ∀ c, PropFam.val (G.app _ c) ↔ (PropFam.val c ∨ ∃ j, PropFam.val (V j)) := by
  have hins : ∀ (c : Prop) (v : {j : Fin n // j ≠ i} → Prop),
      (∃ a, (if h : a = i then c else v ⟨a, h⟩)) ↔ (c ∨ ∃ j, v j) := fun c v => by
    constructor
    · rintro ⟨a, ha⟩
      by_cases h : a = i
      · rw [dif_pos h] at ha
        exact Or.inl ha
      · rw [dif_neg h] at ha
        exact Or.inr ⟨⟨a, h⟩, ha⟩
    · rintro (hc | ⟨j, hj⟩)
      · exact ⟨i, by rw [dif_pos rfl]; exact hc⟩
      · exact ⟨j.1, by rw [dif_neg j.2]; exact hj⟩
  constructor
  · rintro ⟨F, T, L, hF, hT, rfl, hi, hj⟩ c
    obtain ⟨q, hq⟩ := exists_nerveEquiv_eq_of (L.app _ c)
    have vF : ∀ j, val ((F j).app _ (L.app _ c)) ↔ q j := fun j =>
      (val_iff_of_nerveEquiv_eq
        (nerveEquiv_app_of_isAssociatedFunctor (FinPtd.rho n j) (hF j) _ hq)).trans
          (push_rho j q 0)
    have vT : val (T.app _ (L.app _ c)) ↔ ∃ a, q a :=
      (val_iff_of_nerveEquiv_eq
        (nerveEquiv_app_of_isAssociatedFunctor (FinPtd.fold n) hT _ hq)).trans
          (push_fold n q 0)
    have key : ∀ {f g : (underlying PropFam.proj.{w} : SSet.{w}) ⟶ underlying PropFam.proj.{w}},
        AreNaturallyEquivalent f g → f.app _ c = g.app _ c := fun h =>
      congrArg (fun φ : (underlying PropFam.proj.{w} : SSet.{w}) ⟶ underlying PropFam.proj.{w} =>
        φ.app _ c) (eq_of_areNaturallyEquivalent h)
    have bi : q i ↔ val c := (vF i).symm.trans (iff_of_eq (congrArg val (key hi)))
    have bj : ∀ j : {j : Fin n // j ≠ i}, q j ↔ val (V j) := fun j =>
      (vF j).symm.trans (iff_of_eq (congrArg val ((key (hj j)).trans (const_app_vertex (V j) c))))
    refine vT.trans ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      by_cases h : a = i
      · exact Or.inl (bi.1 (h ▸ ha))
      · exact Or.inr ⟨⟨a, h⟩, (bj ⟨a, h⟩).1 ha⟩
    · rintro (hc | ⟨j, hj⟩)
      · exact ⟨i, bi.2 hc⟩
      · exact ⟨j.1, (bj j).2 hj⟩
  · intro hG
    have hval : ∀ (α : FinPtd.of.{w} n ⟶ FinPtd.of 1)
        (c : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌),
        val ((insertMap.{w} i (fun j => val (V j)) ≫ pushMap α).app _ c) ↔
          push α (fun a => if h : a = i then val c else val (V ⟨a, h⟩)) 0 := fun α c =>
      val_iff_of_nerveEquiv_eq (nerveEquiv_app_of_isAssociatedFunctor α
        (isAssociatedFunctor_pushMap α) _ (nerveEquiv_insertMap_app i _ c))
    have ei : insertMap.{w} i (fun j => val (V j)) ≫ pushMap (FinPtd.rho.{w} n i) = 𝟙 _ :=
      hom_ext fun c => (hval _ c).trans ((push_rho i _ 0).trans (iff_of_eq (dif_pos rfl)))
    have ej : ∀ j : {j : Fin n // j ≠ i},
        insertMap.{w} i (fun j => val (V j)) ≫ pushMap (FinPtd.rho.{w} n j) = const (V j) :=
      fun j => hom_ext fun c => (hval _ c).trans ((push_rho j.1 _ 0).trans
        ((iff_of_eq (dif_neg j.2)).trans
          (iff_of_eq (congrArg val (const_app_vertex (V j) c).symm))))
    have eT : G = insertMap.{w} i (fun j => val (V j)) ≫ pushMap (FinPtd.fold.{w} n) :=
      hom_ext fun c => (hG c).trans
        (((hval _ c).trans (push_fold n _ 0)).trans
          (hins (val c) fun j => val (V j))).symm
    refine ⟨fun j => pushMap (FinPtd.rho.{w} n j), pushMap (FinPtd.fold.{w} n),
      insertMap i (fun j => val (V j)), fun j => isAssociatedFunctor_pushMap _,
      isAssociatedFunctor_pushMap _, eT, ?_, fun j => ?_⟩
    · rw [ei]
      exact areNaturallyEquivalent_refl _
    · rw [ej j]
      exact areNaturallyEquivalent_refl _

/-- Every truth value is the value of an object of the underlying infinity-category of truth
values. -/
theorem exists_val_iff (v : Prop) :
    ∃ c : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌, PropFam.val c ↔ v :=
  ⟨(fibreIso.{w} 1).hom.app _ (nerveEquiv.symm ⟨fun _ => v⟩),
    val_iff_of_nerveEquiv_eq (nerveEquiv_fibreIso_hom_app _)⟩

/-- The symmetric monoidal infinity-category of truth values is compatible with `K`-indexed
colimits exactly when `K` has a vertex: every diagram of truth values has a colimit, its
disjunction, and the disjunction with fixed truth values preserves nonempty disjunctions, but
not the empty one. -/
theorem isCompatibleWithColimitsOfShape_proj_iff (K : SSet.{w}) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) PropFam.proj.{w} ↔ Nonempty (K _⦋0⦌) := by
  rw [isCompatibleWithColimitsOfShape_id_iff]
  constructor
  · intro h
    by_contra hK
    obtain ⟨V, hV⟩ := exists_val_iff.{w} True
    obtain ⟨x, hx⟩ := exists_val_iff.{w} False
    have hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor PropFam.proj.{w} (NFin.rho 2)
        (NFin.fold 2) 1 (fun _ => V) (const V) :=
      (isTensorFunctor_proj_iff 2 1 (fun _ => V) (const V)).2 fun c =>
        ⟨fun _ => Or.inr ⟨⟨0, by decide⟩, hV.2 trivial⟩,
          fun _ => (congrArg val (const_app_vertex V c)).mpr (hV.2 trivial)⟩
    have hcol : IsColimitCocone (const x : K ⊗ Δ[1] ⟶ (underlying PropFam.proj.{w} : SSet.{w})) x :=
      (isColimitCocone_iff _ x).2 ⟨rfl, fun hvx => (hx.1 hvx).elim⟩
    obtain ⟨k, -⟩ := ((isColimitCocone_iff _ _).1 (h.2 2 1 _ (const V) hG _ x hcol)).2
      ((congrArg val (const_app_vertex V x)).mpr (hV.2 trivial))
    exact hK ⟨k⟩
  · rintro ⟨k₀⟩
    refine ⟨fun D => ?_, fun n i V G hG h x hx => ?_⟩
    · obtain ⟨x, hx⟩ := exists_val_iff.{w} (∃ k : K _⦋0⦌, val (D.app _ k))
      obtain ⟨h, h0, hcol⟩ := (exists_isColimitCocone_iff D x).2 hx
      exact ⟨h, x, h0, hcol⟩
    · have hval := (isTensorFunctor_proj_iff n i V G).1 hG
      obtain ⟨hx1, hx2⟩ := (isColimitCocone_iff h x).1 hx
      refine (isColimitCocone_iff _ _).2 ⟨?_, fun hv => ?_⟩
      · rw [← Category.assoc, hx1, const_comp]
      · rcases (hval x).1 hv with hvx | hV
        · obtain ⟨k, hk⟩ := hx2 hvx
          exact ⟨k, (hval _).2 (Or.inl hk)⟩
        · exact ⟨k₀, (hval _).2 (Or.inr hV)⟩

/-- The truth values, with disjunction as tensor product, form a symmetric monoidal
infinity-category that is compatible with `K`-indexed colimits for every sifted `K`, since a
sifted simplicial set has a vertex. -/
theorem isSymmetricMonoidal_proj_and_isCompatibleWithColimitsOfShape_of_isSifted :
    IsSymmetricMonoidal PropFam.proj.{w} ∧
      ∀ K : SSet.{w}, IsSifted K → IsCompatibleWithColimitsOfShape K (𝟙 _) PropFam.proj.{w} :=
  ⟨inferInstance, fun K hK => (isCompatibleWithColimitsOfShape_proj_iff K).2 hK.1⟩

/-! ### Categories of elements and commutative monoids -/

/-- For the nerve of the category of elements of a functor `F` from pointed finite sets to
sets, over the nerve of pointed finite sets: the vertex `⟨⟨1⟩, a⟩` of the underlying
infinity-category given by an element `a` of the value of `F` at `{*, 1}`. -/
def elementVertex (F : FinPtd.{u} ⥤ Type u) (a : F.obj (FinPtd.of 1)) :
    (underlying (C := nerve F.Elements) (nerveMap (CategoryOfElements.π F)) : SSet.{u}) _⦋0⦌ :=
  ⟨nerveEquiv.symm (F.elementsMk (FinPtd.of 1) a),
    (fibreElementsEquiv_symm_zero_val F (FinPtd.of 1) a) ▸
      ((fibreElementsEquiv F (FinPtd.of 1) (op ⦋0⦌)).symm a).2⟩

/-- The vertex given by an element is the vertex attached to it by the identification of the
fibre with the set of elements. -/
theorem elementVertex_eq (F : FinPtd.{u} ⥤ Type u) (a : F.obj (FinPtd.of 1)) :
    elementVertex F a = (fibreElementsEquiv F (FinPtd.of 1) (op ⦋0⦌)).symm a :=
  Subtype.ext (fibreElementsEquiv_symm_zero_val F (FinPtd.of 1) a).symm

/-- Every vertex of the underlying infinity-category of the nerve of the category of elements
is given by exactly one element of the value of the functor at `{*, 1}`. -/
theorem elementVertex_bijective (F : FinPtd.{u} ⥤ Type u) :
    Function.Bijective (elementVertex F) := by
  have h : elementVertex F = (fibreElementsEquiv F (FinPtd.of 1) (op ⦋0⦌)).symm :=
    funext (elementVertex_eq F)
  rw [h]
  exact (fibreElementsEquiv F (FinPtd.of 1) (op ⦋0⦌)).symm.bijective

/-- In the nerve of the category of elements of a functor `F` from pointed finite sets to
sets, a map `G` of the underlying infinity-category is an `n`-fold tensor product in the
`i`-th variable, the other variables being fixed at the objects given by `a j`, exactly when
it sends the object given by each `c` to the object given by a tensor product of `c` and the
`a j`: the image, under the map induced by the fold map, of an element of the value of `F` at
`{*, 1, …, n}` whose image under the map induced by `ρ^i` is `c` and whose images under the
maps induced by the other `ρ^j` are the `a j`. -/
theorem isTensorFunctor_nerveMap_π_iff (F : FinPtd.{u} ⥤ Type u) (n : ℕ) (i : Fin n)
    (a : {j : Fin n // j ≠ i} → F.obj (FinPtd.of 1))
    (G : (underlying (C := nerve F.Elements) (nerveMap (CategoryOfElements.π F)) : SSet.{u}) ⟶
      underlying (nerveMap (CategoryOfElements.π F))) :
    IsCompatibleWithColimitsOfShape.IsTensorFunctor (nerveMap (CategoryOfElements.π F))
        (NFin.rho n) (NFin.fold n) i (fun j => elementVertex F (a j)) G ↔
      ∀ c : F.obj (FinPtd.of 1), ∃ x : F.obj (FinPtd.of n),
        F.map (FinPtd.rho n i) x = c ∧
          (∀ j : {j : Fin n // j ≠ i}, F.map (FinPtd.rho n j) x = a j) ∧
            G.app _ (elementVertex F c) = elementVertex F (F.map (FinPtd.fold n) x) := by
  have key : IsCompatibleWithColimitsOfShape.IsTensorFunctor
      (nerveMap (CategoryOfElements.π F)) (NFin.rho n) (NFin.fold n) i
      (fun j => (fibreElementsEquiv F (FinPtd.of 1) (op ⦋0⦌)).symm (a j)) G ↔ _ :=
    exists_comp_fibreElements_iff F (FinPtd.rho.{u} n) (FinPtd.fold n) i a G
  have hV := iff_of_eq (congrArg (fun V => IsCompatibleWithColimitsOfShape.IsTensorFunctor
    (nerveMap (CategoryOfElements.π F)) (NFin.rho n) (NFin.fold n) i V G)
    (funext fun j : {j : Fin n // j ≠ i} => elementVertex_eq F (a j)))
  have hc : ∀ (c : F.obj (FinPtd.of 1)) (x : F.obj (FinPtd.of n)),
      G.app _ (elementVertex F c) = elementVertex F (F.map (FinPtd.fold n) x) ↔
        G.app _ ((fibreElementsEquiv F (FinPtd.of 1) (op ⦋0⦌)).symm c) =
          (fibreElementsEquiv F (FinPtd.of 1) (op ⦋0⦌)).symm (F.map (FinPtd.fold n) x) :=
    fun c x => iff_of_eq (congrArg₂ (fun a b => G.app _ a = b) (elementVertex_eq F c)
      (elementVertex_eq F _))
  refine (hV.trans key).trans (forall_congr' fun c => exists_congr fun x => ?_)
  exact and_congr_right fun _ => and_congr_right fun _ => (hc c x).symm

open SymmetricMonoidalSanity in
/-- In the symmetric monoidal infinity-category of a commutative monoid `M`, the `n`-fold
tensor products in the `i`-th variable, the other variables being fixed at the objects given
by elements `a j`, are the maps sending the object given by each `c` to the object given by
the product of `c` and the `a j`. -/
theorem isTensorFunctor_monoid_iff (M : Type u) [CommMonoid M] (n : ℕ) (i : Fin n)
    (a : {j : Fin n // j ≠ i} → M)
    (G : (underlying (C := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) : SSet.{u}) ⟶
      underlying (nerveMap (CategoryOfElements.π (monoidFunctor M)))) :
    IsCompatibleWithColimitsOfShape.IsTensorFunctor
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) (NFin.rho n) (NFin.fold n) i
        (fun j => elementVertex (monoidFunctor M) fun _ => a j) G ↔
      ∀ c : M, G.app _ (elementVertex (monoidFunctor M) fun _ => c) =
        elementVertex (monoidFunctor M) fun _ => c * ∏ j, a j := by
  have hfold : ∀ x : Fin n → M,
      (monoidFunctor M).map (FinPtd.fold n) x = fun _ => ∏ k, x k := fun x => by
    funext j
    change ∏ k with (some (0 : Fin 1)) = some j, x k = ∏ k, x k
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp
  have hprod : ∀ x : Fin n → M, ∏ k, x k = x i * ∏ j : {j : Fin n // j ≠ i}, x j := fun x =>
    (Fintype.prod_eq_mul_prod_compl i x).trans
      (congrArg (x i * ·) (Finset.prod_subtype _ (by simp) x))
  refine (isTensorFunctor_nerveMap_π_iff (monoidFunctor M) n i (fun j _ => a j) G).trans ⟨?_, ?_⟩
  · intro h c
    obtain ⟨x, hi, hj, hx⟩ := h fun _ => c
    have ei : x i = c := (monoidFunctor_map_rho M n i x 0).symm.trans (congrFun hi 0)
    have ej : ∀ j : {j : Fin n // j ≠ i}, x j = a j := fun j =>
      (monoidFunctor_map_rho M n j x 0).symm.trans (congrFun (hj j) 0)
    have e : (monoidFunctor M).map (FinPtd.fold n) x = fun _ => c * ∏ j, a j :=
      (hfold x).trans (funext fun _ => (hprod x).trans
        (congrArg₂ (· * ·) ei (Fintype.prod_congr _ _ ej)))
    exact hx.trans (congrArg (elementVertex (monoidFunctor M)) e)
  · intro h c
    have hc : c = fun _ => c 0 := funext fun j => congrArg c (Subsingleton.elim j 0)
    refine ⟨fun k => if hk : k = i then c 0 else a ⟨k, hk⟩, ?_, fun j => ?_, ?_⟩
    · exact funext fun j => (monoidFunctor_map_rho M n i _ j).trans
        ((dif_pos rfl).trans (congrArg c (Subsingleton.elim 0 j)))
    · exact funext fun k => (monoidFunctor_map_rho M n j _ k).trans (dif_neg j.2)
    · have e : (monoidFunctor M).map (FinPtd.fold n)
          (fun k => if hk : k = i then c 0 else a ⟨k, hk⟩) = fun _ => c 0 * ∏ j, a j :=
        (hfold _).trans (funext fun _ => (hprod _).trans
          (congrArg₂ (· * ·) (dif_pos rfl) (Fintype.prod_congr _ _ fun j => dif_neg j.2)))
      exact (congrArg (fun c' => G.app _ (elementVertex (monoidFunctor M) c')) hc).trans
        ((h (c 0)).trans (congrArg (elementVertex (monoidFunctor M)) e.symm))

/-- For a simplicial set `K` without vertices, the nerve of the category of elements of a
functor `F` from pointed finite sets to sets is compatible with `K`-indexed colimits exactly
when the value of `F` at `{*, 1}` has exactly one element: the underlying infinity-category has
no edges between distinct objects, so the empty diagram has a colimit there only when there is
exactly one object, and then every map preserves it. -/
theorem isCompatibleWithColimitsOfShape_nerveMap_π_iff_of_isEmpty (F : FinPtd.{u} ⥤ Type u)
    (K : SSet.{u}) [IsEmpty (K _⦋0⦌)] :
    IsCompatibleWithColimitsOfShape K (𝟙 _) (nerveMap (CategoryOfElements.π F)) ↔
      Nonempty (Unique (F.obj (FinPtd.of 1))) := by
  refine (isCompatibleWithColimitsOfShape_id_iff K _).trans ⟨fun h => ?_, ?_⟩
  · exact (hasColimitsOfShape_fibre_nerveMap_π_iff_of_isEmpty F (FinPtd.of 1) K).1 h.1
  · rintro ⟨hu⟩
    refine ⟨(hasColimitsOfShape_fibre_nerveMap_π_iff_of_isEmpty F (FinPtd.of 1) K).2 ⟨hu⟩,
      fun n i V G _ h x _ => ?_⟩
    exact isColimitCocone_of_subsingleton_hom
      (fun _ f g => fibreElements_hom_subsingleton F (FinPtd.of 1) f g) _ _

/-! ### Sets with disjoint union -/

/-- For sets with disjoint union, the nerve of finite families of types over the nerve of
pointed finite sets, tensor functors exist for every number of variables and all fixed
objects, and each of them is the nerve of a functor naturally isomorphic to the disjoint union
with the disjoint union of the fixed sets. -/
theorem exists_isTensorFunctor_typeFam_and_iso_sumLeft (n : ℕ) (i : Fin n)
    (V : {j : Fin n // j ≠ i} → (underlying TypeFam.proj : SSet.{1}) _⦋0⦌) :
    (∃ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor TypeFam.proj (NFin.rho n)
        (NFin.fold n) i V G) ∧
      ∀ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor TypeFam.proj (NFin.rho n)
          (NFin.fold n) i V G →
        ∃ Γ : Type ⥤ Type,
          Nonempty (Γ ≅ TypeFam.sumLeft (Σ j : {j : Fin n // j ≠ i},
            nerveEquiv (TypeFam.underlyingIso.inv.app _ (V j)))) ∧
          G = TypeFam.underlyingIso.inv ≫ nerveMap Γ ≫ TypeFam.underlyingIso.hom :=
  ⟨TypeFam.exists_isTensorFunctor n i V, TypeFam.exists_iso_sumLeft_of_isTensorFunctor n i V⟩

/-- Sets with disjoint union are compatible with the colimits indexed by a simplicial set `K`
with a small set of vertices exactly when `K` is connected: the nerve of the category of sets
has these colimits, and the disjoint union with a fixed nonempty set preserves the colimits
of connected shapes only. -/
theorem isCompatibleWithColimitsOfShape_typeFam_iff (K : SSet.{1}) [Small.{0} (K _⦋0⦌)] :
    IsCompatibleWithColimitsOfShape K (𝟙 _) TypeFam.proj ↔ K.IsConnected :=
  TypeFam.isCompatibleWithColimitsOfShape_proj_iff K

/-- Sets with disjoint union form a symmetric monoidal infinity-category that is compatible
with `K`-indexed colimits for every sifted `K` with a small set of vertices. -/
theorem isSymmetricMonoidal_typeFam_and_isCompatibleWithColimitsOfShape_of_isSifted :
    IsSymmetricMonoidal TypeFam.proj ∧
      ∀ K : SSet.{1}, Small.{0} (K _⦋0⦌) → IsSifted K →
        IsCompatibleWithColimitsOfShape K (𝟙 _) TypeFam.proj :=
  ⟨inferInstance, fun K _ hK => TypeFam.isCompatibleWithColimitsOfShape_proj K hK⟩

/-- The constant simplicial set on a small type with two distinct points has a vertex and is
not sifted: truth values are compatible with the colimits that it indexes, and sets with
disjoint union are not. -/
theorem not_isCompatibleWithColimitsOfShape_typeFam_const {P : Type 1} [Small.{0} P]
    {a b : P} (h : a ≠ b) :
    IsCompatibleWithColimitsOfShape ((SimplicialObject.const (Type 1)).obj P) (𝟙 _)
        PropFam.proj.{1} ∧
      ¬ IsCompatibleWithColimitsOfShape ((SimplicialObject.const (Type 1)).obj P) (𝟙 _)
        TypeFam.proj :=
  ⟨(isCompatibleWithColimitsOfShape_proj_iff _).2 ⟨a⟩,
    TypeFam.not_isCompatibleWithColimitsOfShape_proj_const h⟩

/-! ### Sets with the cartesian product -/

/-- The tensor functors of sets with the cartesian product: for every `n`, every variable `i`
and every choice of sets `W j` for the other variables there is an `n`-fold tensor product in
the variable `i`, and every such functor is the nerve of a functor naturally isomorphic to
`X ↦ (∀ j, W j) × X`, the product with the product of the `W j`. -/
theorem exists_isTensorFunctor_typeProd_and_forall_iso_prodLeft (n : ℕ) (i : Fin n)
    (V : {j : Fin n // j ≠ i} → (underlying TypeProd.proj : SSet.{1}) _⦋0⦌) :
    (∃ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor TypeProd.proj (NFin.rho n)
      (NFin.fold n) i V G) ∧
      ∀ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor TypeProd.proj (NFin.rho n)
        (NFin.fold n) i V G →
        ∃ Γ : Type ⥤ Type,
          Nonempty (Γ ≅ TypeProd.prodLeft (∀ j : {j : Fin n // j ≠ i},
            nerveEquiv (TypeProd.underlyingIso.inv.app _ (V j)))) ∧
          G = TypeProd.underlyingIso.inv ≫ nerveMap Γ ≫ TypeProd.underlyingIso.hom :=
  ⟨TypeProd.exists_isTensorFunctor n i V, TypeProd.exists_iso_prodLeft_of_isTensorFunctor n i V⟩

/-- Sets with the cartesian product form a symmetric monoidal infinity-category that is
compatible with `K`-indexed colimits for every `K` with a small set of vertices, connected or
not: the product with a fixed set preserves all colimits of sets. -/
theorem isSymmetricMonoidal_typeProd_and_isCompatibleWithColimitsOfShape :
    IsSymmetricMonoidal TypeProd.proj ∧
      ∀ K : SSet.{1}, Small.{0} (K _⦋0⦌) →
        IsCompatibleWithColimitsOfShape K (𝟙 _) TypeProd.proj :=
  ⟨inferInstance, fun K _ => TypeProd.isCompatibleWithColimitsOfShape_proj K⟩

/-- The notion sees the tensor product and not only the underlying infinity-category: sets
with the cartesian product and sets with disjoint union have the same underlying
infinity-category, and for the constant simplicial set on a small type with two distinct
points the first are compatible with the colimits that it indexes and the second are not. -/
theorem isCompatibleWithColimitsOfShape_typeProd_const_and_not_typeFam {P : Type 1}
    [Small.{0} P] {a b : P} (h : a ≠ b) :
    IsCompatibleWithColimitsOfShape ((SimplicialObject.const (Type 1)).obj P) (𝟙 _)
        TypeProd.proj ∧
      ¬ IsCompatibleWithColimitsOfShape ((SimplicialObject.const (Type 1)).obj P) (𝟙 _)
        TypeFam.proj :=
  have : Small.{0} (((SimplicialObject.const (Type 1)).obj P : SSet.{1}) _⦋0⦌) :=
    inferInstanceAs (Small.{0} P)
  ⟨TypeProd.isCompatibleWithColimitsOfShape_proj _,
    TypeFam.not_isCompatibleWithColimitsOfShape_proj_const h⟩

end TensorColimitsSanity

end InfinityCat
