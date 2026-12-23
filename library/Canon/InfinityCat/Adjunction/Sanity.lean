import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.Equivalence.Sanity
import Canon.InfinityCat.FinPointed
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.LoopTwist
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityCat.NerveQCat
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for adjunctions between infinity-categories

Between the nerves of two categories, the adjunctions of infinity-categories are exactly the
adjunctions of functors: the unit and the counit are the maps of the unit and the counit of a
unique adjunction of functors, and the adjunction is an adjoint equivalence exactly when these
are natural isomorphisms.  The projection of a small category to the point has the inclusion of
an object as a right adjoint exactly when the object is terminal, and a functor whose nerve is
an equivalence is the left adjoint of an adjoint equivalence.  Adjunctions between nerves of
preorders are Galois connections: the inclusion of the least element of `ℕ` is left adjoint to
the projection to the point and this adjunction is not an adjoint equivalence, the projection
of `{0 < 1}` to the point is left adjoint to the inclusion of the greatest element, and the
projection of `ℕ` to the point has no right adjoint.

One-sided inverses are not enough for an adjoint equivalence: the inclusion of the zero object
`{*}` of the category of pointed finite sets is left adjoint to the projection to the point,
and this adjunction is not an adjoint equivalence, since no map from `{*}` to `{*, 1}` is
invertible, although every component of its counit has a one-sided inverse.

The triangle equalities are not automatic: on the nerve of the one-object category of the
monoid of natural numbers under multiplication, the only adjunction from the identity functor
to itself has the identity as unit and counit, and on any nerve an adjunction between identity
functors is an adjoint equivalence.  Each of the two triangle equalities is needed: the
inclusion of the object of that one-object category and the projection to the point are not
adjoint in either order, although the number `0` gives a transformation that satisfies one of
the two equalities.

For arbitrary quasicategories: the identity functor is adjoint to itself, an isomorphism is
adjoint to its inverse, an adjoint equivalence has an equivalence as left adjoint, every
adjunction between Kan complexes is an adjoint equivalence, and a vertex whose inclusion is
left adjoint to the projection to the point has an edge to every vertex.  An adjunction induces
adjunctions on quasicategories of functors, by composition on the outside and on the inside.
Adjunctions are those of the homotopy 2-category, Mathlib's bicategory of quasicategories, with
the homotopy classes of the unit and the counit; hence they compose.  An adjoint equivalence is
an adjunction with invertible unit and counit in that 2-category, and every equivalence of
quasicategories is the left adjoint of one.

The triangle equalities are equalities of natural transformations, not of their components: on
the Kan complex `K(ℤ/2, 1) × K(ℤ/2, 2)` the twist `(b, z, t) ↦ (b, z + b ∪ dt)` is constant at
every vertex, yet it is no counit for the constant unit.  It is the counit for itself as unit.
-/

namespace InfinityCat

namespace AdjunctionSanity

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

section Nerve

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F : C ⥤ D} {G : D ⥤ C}

/-- The adjunction between the nerves of two adjoint functors: its unit and counit are the
maps of the unit and the counit, and the triangle equalities are witnessed by the prisms of
the triangle identities. -/
noncomputable def ofAdjunction (a : F ⊣ G) : Adjunction (nerveQCatMap F) (nerveQCatMap G) where
  unit := nerveHomotopy a.unit
  counit := nerveHomotopy a.counit
  ι₀_unit := ι₀_nerveHomotopy a.unit
  ι₁_unit := ι₁_nerveHomotopy a.unit
  ι₀_counit := ι₀_nerveHomotopy a.counit
  ι₁_counit := ι₁_nerveHomotopy a.counit
  left_triangle := (exists_prisms_of_adjunction a).1
  right_triangle := (exists_prisms_of_adjunction a).2

/-- Every adjunction between the nerves of two functors comes from an adjunction of the
functors: its unit and its counit are the maps of the unit and the counit of an adjunction
`F ⊣ G`. -/
theorem exists_adjunction_unit_counit (adj : Adjunction (nerveQCatMap F) (nerveQCatMap G)) :
    ∃ a : F ⊣ G, adj.unit = nerveHomotopy a.unit ∧ adj.counit = nerveHomotopy a.counit :=
  exists_adjunction_of_prisms adj.unit adj.counit adj.ι₀_unit adj.ι₁_unit adj.ι₀_counit
    adj.ι₁_counit adj.left_triangle adj.right_triangle

/-- The nerves of two functors are adjoint as functors of infinity-categories exactly when the
functors are adjoint. -/
theorem nonempty_adjunction_nerve_iff :
    Nonempty (Adjunction (nerveQCatMap F) (nerveQCatMap G)) ↔ Nonempty (F ⊣ G) :=
  ⟨fun ⟨adj⟩ => (exists_adjunction_unit_counit adj).elim fun a _ => ⟨a⟩,
    fun ⟨a⟩ => ⟨ofAdjunction a⟩⟩

/-- The adjunction between the nerves of two adjoint functors is an adjoint equivalence exactly
when the unit and the counit of the adjunction of functors are natural isomorphisms. -/
theorem isAdjointEquivalence_ofAdjunction_iff (a : F ⊣ G) :
    (ofAdjunction a).IsAdjointEquivalence ↔ IsIso a.unit ∧ IsIso a.counit := by
  rw [NatTrans.isIso_iff_isIso_app, NatTrans.isIso_iff_isIso_app]
  exact and_congr (isInvertibleTransformation_nerveHomotopy_iff a.unit)
    (isInvertibleTransformation_nerveHomotopy_iff a.counit)

/-- The nerve of an equivalence of categories is an adjoint equivalence. -/
theorem isAdjointEquivalence_ofAdjunction_equivalence (e : C ≌ D) :
    (ofAdjunction e.toAdjunction).IsAdjointEquivalence :=
  (isAdjointEquivalence_ofAdjunction_iff _).2
    ⟨(inferInstance : IsIso e.unit), (inferInstance : IsIso e.counit)⟩

/-- Left adjoints are unique: two functors whose nerves are left adjoint to the nerve of the
same functor have naturally equivalent nerves. -/
theorem areNaturallyEquivalent_of_adjunction {F' : C ⥤ D}
    (adj : Adjunction (nerveQCatMap F) (nerveQCatMap G))
    (adj' : Adjunction (nerveQCatMap F') (nerveQCatMap G)) :
    AreNaturallyEquivalent (nerveMap F) (nerveMap F') := by
  obtain ⟨a, -, -⟩ := exists_adjunction_unit_counit adj
  obtain ⟨a', -, -⟩ := exists_adjunction_unit_counit adj'
  exact ⟨nerveHomotopy (a.leftAdjointUniq a').hom, ι₀_nerveHomotopy _, ι₁_nerveHomotopy _,
    (isInvertibleTransformation_nerveHomotopy_iff _).2 fun j => inferInstance⟩

/-- An adjunction from the identity functor of a nerve to itself is an adjoint equivalence:
by the triangle equality and naturality, the unit and the counit are inverse to each other. -/
theorem isAdjointEquivalence_of_adjunction_id
    (adj : Adjunction (𝟙 (nerveQCat C)) (𝟙 (nerveQCat C))) : adj.IsAdjointEquivalence := by
  obtain ⟨a, hu, hc⟩ := exists_adjunction_of_prisms (F := 𝟭 C) (G := 𝟭 C) adj.unit adj.counit
    adj.ι₀_unit adj.ι₁_unit adj.ι₀_counit adj.ι₁_counit adj.left_triangle adj.right_triangle
  have h₁ : ∀ x : C, a.unit.app x ≫ a.counit.app x = 𝟙 x := a.left_triangle_components
  have h₂ : ∀ x : C, a.counit.app x ≫ a.unit.app x = 𝟙 x := fun x =>
    (a.unit.naturality (a.counit.app x)).trans (h₁ x)
  refine ⟨?_, ?_⟩
  · rw [hu]
    exact (isInvertibleTransformation_nerveHomotopy_iff _).2 fun x => ⟨_, h₁ x, h₂ x⟩
  · rw [hc]
    exact (isInvertibleTransformation_nerveHomotopy_iff _).2 fun x => ⟨_, h₂ x, h₁ x⟩

end Nerve

section Small

variable {E E' : Type u} [Category.{u} E] [Category.{u} E']

/-- The projection of a category to the point has the inclusion of an object `t` as a right
adjoint exactly when `t` is a terminal object. -/
theorem nonempty_adjunction_const_iff_isTerminal (t : E) :
    Nonempty (Adjunction (nerveQCatMap ((Functor.const E).obj PUnit.unit))
      (nerveQCatMap ((Functor.const PUnit.{u + 1}).obj t))) ↔ Nonempty (Limits.IsTerminal t) := by
  constructor
  · rintro ⟨adj⟩
    obtain ⟨a, -, -⟩ := exists_adjunction_unit_counit adj
    exact ⟨Limits.IsTerminal.ofUniqueHom (fun x => a.unit.app x) fun x m =>
      (a.homEquiv x PUnit.unit).symm.injective (Subsingleton.elim _ _)⟩
  · rintro ⟨hT⟩
    exact ⟨ofAdjunction
      { unit := { app := fun x => hT.from x, naturality := fun _ _ _ => hT.hom_ext _ _ }
        counit := { app := fun _ => 𝟙 _, naturality := fun _ _ _ => Subsingleton.elim _ _ }
        left_triangle_components := fun _ => Subsingleton.elim _ _
        right_triangle_components := fun _ => hT.hom_ext _ _ }⟩

/-- An equivalence can be promoted to an adjoint equivalence: a functor between small
categories whose nerve is an equivalence of infinity-categories is the left adjoint of an
adjunction between the nerves that is an adjoint equivalence. -/
theorem exists_isAdjointEquivalence_of_isEquivalence (F : E ⥤ E')
    (h : IsEquivalence (nerveMap F)) :
    ∃ (G : E' ⥤ E) (adj : Adjunction (nerveQCatMap F) (nerveQCatMap G)),
      adj.IsAdjointEquivalence := by
  have := (EquivalenceSanity.isEquivalence_nerveMap_iff F).1 h
  exact ⟨F.inv, ofAdjunction F.asEquivalence.toAdjunction,
    isAdjointEquivalence_ofAdjunction_equivalence F.asEquivalence⟩

end Small

section Preorder

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- Between nerves of preorders, adjunctions are Galois connections. -/
theorem nonempty_adjunction_iff_galoisConnection (l : P →o Q) (r : Q →o P) :
    Nonempty (Adjunction (nerveQCatMap l.monotone.functor) (nerveQCatMap r.monotone.functor)) ↔
      GaloisConnection l r :=
  nonempty_adjunction_nerve_iff.trans
    ⟨fun ⟨a⟩ => a.gc, fun gc => ⟨gc.adjunction⟩⟩

end Preorder

section Examples

/-- The inclusion of the least natural number is left adjoint to the projection of the natural
numbers to the point. -/
theorem nonempty_adjunction_zero_nat :
    Nonempty (Adjunction (nerveQCatMap ((Functor.const PUnit.{1}).obj (0 : ℕ)))
      (nerveQCatMap ((Functor.const ℕ).obj PUnit.unit))) :=
  ⟨ofAdjunction
    { unit := { app := fun _ => 𝟙 _, naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit := { app := fun n => homOfLE (Nat.zero_le n)
                  naturality := fun _ _ _ => Subsingleton.elim _ _ }
      left_triangle_components := fun _ => Subsingleton.elim _ _
      right_triangle_components := fun _ => Subsingleton.elim _ _ }⟩

/-- No adjunction between the inclusion of the least natural number and the projection to the
point is an adjoint equivalence: the counit at `1` is the non-invertible arrow `0 ⟶ 1`. -/
theorem not_isAdjointEquivalence_zero_nat
    (adj : Adjunction (nerveQCatMap ((Functor.const PUnit.{1}).obj (0 : ℕ)))
      (nerveQCatMap ((Functor.const ℕ).obj PUnit.unit))) : ¬ adj.IsAdjointEquivalence := by
  intro h
  obtain ⟨a, -, hc⟩ := exists_adjunction_unit_counit adj
  have h' : IsInvertibleTransformation (nerveHomotopy a.counit) := hc ▸ h.2
  have := (isInvertibleTransformation_nerveHomotopy_iff _).1 h' 1
  exact absurd (leOfHom (inv (a.counit.app 1))) (by decide)

/-- The projection of the preorder `{0 < 1}` to the point is left adjoint to the inclusion of
the greatest element. -/
theorem nonempty_adjunction_fin_two_one :
    Nonempty (Adjunction (nerveQCatMap ((Functor.const (Fin 2)).obj PUnit.unit))
      (nerveQCatMap ((Functor.const PUnit.{1}).obj (1 : Fin 2)))) :=
  ⟨ofAdjunction
    { unit := { app := fun i => homOfLE (Fin.le_last i)
                naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit := { app := fun _ => 𝟙 _, naturality := fun _ _ _ => Subsingleton.elim _ _ }
      left_triangle_components := fun _ => Subsingleton.elim _ _
      right_triangle_components := fun _ => Subsingleton.elim _ _ }⟩

/-- No adjunction between the projection of `{0 < 1}` to the point and the inclusion of the
greatest element is an adjoint equivalence: the unit at `0` is the non-invertible arrow
`0 ⟶ 1`. -/
theorem not_isAdjointEquivalence_fin_two_one
    (adj : Adjunction (nerveQCatMap ((Functor.const (Fin 2)).obj PUnit.unit))
      (nerveQCatMap ((Functor.const PUnit.{1}).obj (1 : Fin 2)))) : ¬ adj.IsAdjointEquivalence := by
  intro h
  obtain ⟨a, hu, -⟩ := exists_adjunction_unit_counit adj
  have h' : IsInvertibleTransformation (nerveHomotopy a.unit) := hu ▸ h.1
  have := (isInvertibleTransformation_nerveHomotopy_iff _).1 h' 0
  exact absurd (leOfHom (inv (a.unit.app 0))) (by decide)

/-- The projection of the natural numbers to the point has no right adjoint: the natural
numbers have no greatest element. -/
theorem isEmpty_adjunction_nat_const (n : ℕ) :
    IsEmpty (Adjunction (nerveQCatMap ((Functor.const ℕ).obj PUnit.unit))
      (nerveQCatMap ((Functor.const PUnit.{1}).obj n))) := by
  refine ⟨fun adj => ?_⟩
  obtain ⟨a, -, -⟩ := exists_adjunction_unit_counit adj
  exact absurd (leOfHom (a.unit.app (n + 1))) (Nat.not_succ_le_self n)

/-- On the nerve of the one-object category of the monoid of natural numbers under
multiplication, the only adjunction from the identity functor to itself is the identity
adjunction: its unit and its counit are the constant homotopies.  Here the triangle equality
says that the product of the two natural numbers given by the unit and the counit is `1`. -/
theorem unit_eq_fst_of_adjunction_id_singleObj_nat
    (adj : Adjunction (𝟙 (nerveQCat (SingleObj ℕ))) (𝟙 (nerveQCat (SingleObj ℕ)))) :
    adj.unit = fst _ _ ∧ adj.counit = fst _ _ := by
  obtain ⟨a, hu, hc⟩ := exists_adjunction_of_prisms (F := 𝟭 (SingleObj ℕ))
    (G := 𝟭 (SingleObj ℕ)) adj.unit adj.counit adj.ι₀_unit adj.ι₁_unit adj.ι₀_counit
    adj.ι₁_counit adj.left_triangle adj.right_triangle
  let m : ℕ := a.unit.app (SingleObj.star ℕ)
  let k : ℕ := a.counit.app (SingleObj.star ℕ)
  have h : k * m = 1 := a.left_triangle_components (SingleObj.star ℕ)
  have hη : a.unit = 𝟙 (𝟭 (SingleObj ℕ)) := by
    ext x
    exact Nat.eq_one_of_mul_eq_one_left h
  have hε : a.counit = 𝟙 (𝟭 (SingleObj ℕ)) := by
    ext x
    exact Nat.eq_one_of_mul_eq_one_right h
  rw [hu, hc, hη, hε]
  exact ⟨nerveHomotopy_id _, nerveHomotopy_id _⟩

/-- The inclusion of the object of the one-object category of the monoid of natural numbers
under multiplication is not left adjoint to the projection to the point: the object is not
initial.  The number `0` gives a natural transformation of the shape of a counit, which
satisfies the triangle equality for the right adjoint and fails the one for the left adjoint. -/
theorem isEmpty_adjunction_star_singleObj_nat :
    IsEmpty (Adjunction (nerveQCatMap ((Functor.const PUnit.{1}).obj (SingleObj.star ℕ)))
      (nerveQCatMap ((Functor.const (SingleObj ℕ)).obj PUnit.unit))) := by
  refine ⟨fun adj => ?_⟩
  obtain ⟨a, -, -⟩ := exists_adjunction_unit_counit adj
  let k : ℕ := a.counit.app (SingleObj.star ℕ)
  have h₁ : k * 1 = 1 := a.left_triangle_components PUnit.unit
  have h₂ : k * 1 = 0 * k := a.counit.naturality (X := SingleObj.star ℕ)
    (Y := SingleObj.star ℕ) (0 : ℕ)
  omega

/-- The projection of the one-object category of the monoid of natural numbers under
multiplication to the point is not left adjoint to the inclusion of the object: the object is
not terminal.  The number `0` gives a natural transformation of the shape of a unit, which
satisfies the triangle equality for the left adjoint and fails the one for the right adjoint. -/
theorem isEmpty_adjunction_singleObj_nat_star :
    IsEmpty (Adjunction (nerveQCatMap ((Functor.const (SingleObj ℕ)).obj PUnit.unit))
      (nerveQCatMap ((Functor.const PUnit.{1}).obj (SingleObj.star ℕ)))) := by
  refine ⟨fun adj => ?_⟩
  obtain ⟨a, -, -⟩ := exists_adjunction_unit_counit adj
  let m : ℕ := a.unit.app (SingleObj.star ℕ)
  have h₁ : 1 * m = 1 := a.right_triangle_components PUnit.unit
  have h₂ : m * 0 = 1 * m := a.unit.naturality (X := SingleObj.star ℕ)
    (Y := SingleObj.star ℕ) (0 : ℕ)
  omega

/-- The inclusion of the zero object `{*}` of the category of pointed finite sets is left
adjoint to the projection to the point. -/
theorem nonempty_adjunction_zero_finPtd :
    Nonempty (Adjunction (nerveQCatMap ((Functor.const PUnit.{1}).obj (FinPtd.of.{0} 0)))
      (nerveQCatMap ((Functor.const FinPtd.{0}).obj PUnit.unit))) :=
  ⟨ofAdjunction
    { unit := { app := fun _ => 𝟙 _, naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit := { app := fun n => (fun i => i.elim0 : Fin 0 → Option (Fin n.card))
                  naturality := fun _ _ _ => funext fun i => i.elim0 }
      left_triangle_components := fun _ => funext fun i => i.elim0
      right_triangle_components := fun _ => Subsingleton.elim _ _ }⟩

/-- No adjunction between the inclusion of the zero object of pointed finite sets and the
projection to the point is an adjoint equivalence: the counit at `{*, 1}` is a map from `{*}`,
and no map from `{*}` to `{*, 1}` is invertible. -/
theorem not_isAdjointEquivalence_zero_finPtd
    (adj : Adjunction (nerveQCatMap ((Functor.const PUnit.{1}).obj (FinPtd.of.{0} 0)))
      (nerveQCatMap ((Functor.const FinPtd.{0}).obj PUnit.unit))) :
    ¬ adj.IsAdjointEquivalence := by
  intro h
  obtain ⟨a, -, hc⟩ := exists_adjunction_unit_counit adj
  have h' : IsInvertibleTransformation (nerveHomotopy a.counit) := hc ▸ h.2
  have := (isInvertibleTransformation_nerveHomotopy_iff _).1 h' (FinPtd.of 1)
  have key := congrFun (IsIso.inv_hom_id (a.counit.app (FinPtd.of 1))) (0 : Fin 1)
  cases hinv : inv (a.counit.app (FinPtd.of 1)) (0 : Fin 1) with
  | none =>
    have key' : (inv (a.counit.app (FinPtd.of 1)) (0 : Fin 1)).bind
        (a.counit.app (FinPtd.of 1)) = some (0 : Fin 1) := key
    rw [hinv] at key'
    exact absurd key' (by simp)
  | some j => exact j.elim0

/-- Every component of the counit of such an adjunction has a one-sided inverse: for every
vertex `d` there are an edge `g` back and a `2`-simplex exhibiting a degenerate edge as a
composite of the component at `d` followed by `g`. -/
theorem exists_compStruct_counit_zero_finPtd
    (adj : Adjunction (nerveQCatMap ((Functor.const PUnit.{1}).obj (FinPtd.of.{0} 0)))
      (nerveQCatMap ((Functor.const FinPtd.{0}).obj PUnit.unit)))
    (d : (nerve FinPtd.{0}) _⦋0⦌) :
    ∃ g, Nonempty (Edge.CompStruct
      (Edge.mk' (yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ adj.counit))) g (Edge.id _)) := by
  obtain ⟨a, -, hc⟩ := exists_adjunction_unit_counit adj
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective d
  rw [hc]
  have transport : ∀ {x y x' y' : (nerve FinPtd.{0}) _⦋0⦌} {f : Edge x y} {f' : Edge x' y'},
      f.edge = f'.edge → (∃ g, Nonempty (Edge.CompStruct f g (Edge.id x))) →
        ∃ g, Nonempty (Edge.CompStruct f' g (Edge.id x')) := by
    intro x y x' y' f f' hff hf
    obtain rfl : x = x' := by rw [← f.src_eq, hff, f'.src_eq]
    obtain rfl : y = y' := by rw [← f.tgt_eq, hff, f'.tgt_eq]
    obtain rfl : f = f' := Edge.ext hff
    exact hf
  have retraction : ∀ {x y : FinPtd.{0}} (f : x ⟶ y) (r : y ⟶ x),
      f ≫ r = 𝟙 x → ∃ g, Nonempty (Edge.CompStruct (nerve.edgeMk f) g (Edge.id _)) :=
    fun {x} {y} f r hr =>
      ⟨nerve.edgeMk r, (nerve.edgeMk_id x) ▸ (nerve.nonempty_compStruct_iff _ _ _).2 hr⟩
  exact transport (f := nerve.edgeMk (a.counit.app n))
    (component_nerveHomotopy a.counit n).symm
    (retraction _ (fun _ => none : Fin n.card → Option (Fin 0)) (funext fun i => i.elim0))

end Examples

section Quasicategory

variable {C D : SSet.QCat.{u}}

/-- The identity adjunction of a quasicategory: the identity functor is left adjoint to
itself, with the constant homotopies as unit and counit. -/
def refl (C : SSet.QCat.{u}) : Adjunction (𝟙 C) (𝟙 C) where
  unit := fst _ _
  counit := fst _ _
  ι₀_unit := ι₀_fst _
  ι₁_unit := ι₁_fst _
  ι₀_counit := ι₀_fst _
  ι₁_counit := ι₁_fst _
  left_triangle := ⟨fst _ _, whiskerLeft_fst _ _, rfl, whiskerLeft_fst _ _⟩
  right_triangle := ⟨fst _ _, whiskerLeft_fst _ _, rfl, whiskerLeft_fst _ _⟩

/-- The constant homotopy is an invertible transformation. -/
theorem isInvertibleTransformation_fst (X : SSet.{u}) :
    IsInvertibleTransformation (fst X Δ[1]) := by
  intro k
  have e := component_fst_comp (𝟙 X) k
  rw [Category.comp_id] at e
  exact isInvertibleEdge_of_edge_eq (f := Edge.id k) e.symm
    (EquivalenceSanity.isInvertibleEdge_id k)

/-- The identity adjunction of a quasicategory is an adjoint equivalence. -/
theorem isAdjointEquivalence_refl (C : SSet.QCat.{u}) : (refl C).IsAdjointEquivalence :=
  ⟨isInvertibleTransformation_fst C.obj, isInvertibleTransformation_fst C.obj⟩

/-- An isomorphism of quasicategories and its inverse are adjoint, with the constant
homotopies as unit and counit. -/
def ofIso (e : C ≅ D) : Adjunction e.hom e.inv where
  unit := fst _ _
  counit := fst _ _
  ι₀_unit := ι₀_fst _
  ι₁_unit := (ι₁_fst _).trans (congrArg (fun φ : C ⟶ C => φ.hom) e.hom_inv_id).symm
  ι₀_counit := (ι₀_fst _).trans (congrArg (fun φ : D ⟶ D => φ.hom) e.inv_hom_id).symm
  ι₁_counit := ι₁_fst _
  left_triangle := ⟨fst _ _ ≫ e.hom.hom, whiskerLeft_fst_assoc _ _ _,
    (whiskerLeft_fst_assoc _ _ _).trans (whiskerRight_fst _ _).symm, whiskerLeft_fst_assoc _ _ _⟩
  right_triangle := ⟨fst _ _ ≫ e.inv.hom,
    (whiskerLeft_fst_assoc _ _ _).trans (whiskerRight_fst _ _).symm, whiskerLeft_fst_assoc _ _ _,
    whiskerLeft_fst_assoc _ _ _⟩

/-- The adjunction between an isomorphism of quasicategories and its inverse is an adjoint
equivalence. -/
theorem isAdjointEquivalence_ofIso (e : C ≅ D) : (ofIso e).IsAdjointEquivalence :=
  ⟨isInvertibleTransformation_fst C.obj, isInvertibleTransformation_fst D.obj⟩

/-- If the functor from the point to a quasicategory `C` with value the vertex `x` is left
adjoint to the projection of `C` to the point, then there is an edge from `x` to every vertex
of `C`, the component of the counit: the vertex `x` is initial up to homotopy. -/
theorem nonempty_edge_of_adjunction_const {C : SSet.QCat.{u}} (x : C.obj _⦋0⦌)
    (adj : Adjunction (ObjectProperty.homMk (SSet.const x) : nerveQCat PUnit.{u + 1} ⟶ C)
      (ObjectProperty.homMk (SSet.const (nerveEquiv.symm PUnit.unit)))) (y : C.obj _⦋0⦌) :
    Nonempty (Edge x y) := by
  refine ⟨Edge.mk (SSet.yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ adj.counit)) ?_ ?_⟩
  · rw [δ_one_component, adj.ι₀_counit]
    exact const_app_vertex x _
  · rw [δ_zero_component, adj.ι₁_counit]
    rfl

/-- The left adjoint of an adjoint equivalence is an equivalence of infinity-categories. -/
theorem isEquivalence_of_isAdjointEquivalence {F : C ⟶ D} {G : D ⟶ C} (adj : Adjunction F G)
    (h : adj.IsAdjointEquivalence) : IsEquivalence F.hom :=
  ⟨C.property, D.property, G.hom, ⟨adj.unit, adj.ι₀_unit, adj.ι₁_unit, h.1⟩,
    ⟨adj.counit, adj.ι₀_counit, adj.ι₁_counit, h.2⟩⟩

/-- Every adjunction between Kan complexes is an adjoint equivalence. -/
theorem isAdjointEquivalence_of_kanComplex [KanComplex C.obj] [KanComplex D.obj] {F : C ⟶ D}
    {G : D ⟶ C} (adj : Adjunction F G) : adj.IsAdjointEquivalence :=
  ⟨fun _ => EquivalenceSanity.isInvertibleEdge_of_kanComplex _,
    fun _ => EquivalenceSanity.isInvertibleEdge_of_kanComplex _⟩

end Quasicategory

section Exponential

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- An adjunction induces, for every simplicial set `K`, an adjunction between the
quasicategories of functors out of `K`, by composition with `F` and with `G`. -/
noncomputable def postcomp (adj : Adjunction F G) (K : SSet.{u}) :
    Adjunction (funQCatMap K F) (funQCatMap K G) where
  unit := postcompTransformation K adj.unit
  counit := postcompTransformation K adj.counit
  ι₀_unit := (lift_const_postcompTransformation _ _).trans
    ((congrArg (ihom K).map adj.ι₀_unit).trans ((ihom K).map_id _))
  ι₁_unit := (lift_const_postcompTransformation _ _).trans
    ((congrArg (ihom K).map adj.ι₁_unit).trans ((ihom K).map_comp _ _))
  ι₀_counit := (lift_const_postcompTransformation _ _).trans
    ((congrArg (ihom K).map adj.ι₀_counit).trans ((ihom K).map_comp _ _))
  ι₁_counit := (lift_const_postcompTransformation _ _).trans
    ((congrArg (ihom K).map adj.ι₁_counit).trans ((ihom K).map_id _))
  left_triangle := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
    refine ⟨postcompTransformation K σ,
      (whiskerLeft_postcompTransformation _ _).trans ?_,
      (whiskerLeft_postcompTransformation _ _).trans ?_,
      (whiskerLeft_postcompTransformation _ _).trans ?_⟩
    · rw [h₂]
      exact (postcompTransformation_comp _ _).symm
    · rw [h₀]
      exact (whiskerRight_postcompTransformation _ _).symm
    · rw [h₁]
      exact postcompTransformation_fst_comp _
  right_triangle := by
    obtain ⟨τ, h₂, h₀, h₁⟩ := adj.right_triangle
    refine ⟨postcompTransformation K τ,
      (whiskerLeft_postcompTransformation _ _).trans ?_,
      (whiskerLeft_postcompTransformation _ _).trans ?_,
      (whiskerLeft_postcompTransformation _ _).trans ?_⟩
    · rw [h₂]
      exact (whiskerRight_postcompTransformation _ _).symm
    · rw [h₀]
      exact (postcompTransformation_comp _ _).symm
    · rw [h₁]
      exact postcompTransformation_fst_comp _

/-- An adjunction induces, for every quasicategory `Z`, an adjunction between the
quasicategories of functors into `Z`, in which composition with `G` is the left adjoint of
composition with `F`. -/
noncomputable def precomp (adj : Adjunction F G) (Z : SSet.QCat.{u}) :
    Adjunction (funQCatPre Z G) (funQCatPre Z F) where
  unit := precompTransformation Z.obj adj.unit
  counit := precompTransformation Z.obj adj.counit
  ι₀_unit := (lift_const_precompTransformation _ _).trans
    ((congrArg (fun f => (MonoidalClosed.pre f).app Z.obj) adj.ι₀_unit).trans
      (by rw [MonoidalClosed.pre_id]; rfl))
  ι₁_unit := (lift_const_precompTransformation _ _).trans
    ((congrArg (fun f => (MonoidalClosed.pre f).app Z.obj) adj.ι₁_unit).trans
      (by rw [MonoidalClosed.pre_map]; rfl))
  ι₀_counit := (lift_const_precompTransformation _ _).trans
    ((congrArg (fun f => (MonoidalClosed.pre f).app Z.obj) adj.ι₀_counit).trans
      (by rw [MonoidalClosed.pre_map]; rfl))
  ι₁_counit := (lift_const_precompTransformation _ _).trans
    ((congrArg (fun f => (MonoidalClosed.pre f).app Z.obj) adj.ι₁_counit).trans
      (by rw [MonoidalClosed.pre_id]; rfl))
  left_triangle := by
    obtain ⟨τ, h₂, h₀, h₁⟩ := adj.right_triangle
    refine ⟨precompTransformation Z.obj τ,
      (whiskerLeft_precompTransformation _ _).trans ?_,
      (whiskerLeft_precompTransformation _ _).trans ?_,
      (whiskerLeft_precompTransformation _ _).trans ?_⟩
    · rw [h₂]
      exact (precompTransformation_comp _ _).symm
    · rw [h₀]
      exact (whiskerRight_precompTransformation _ _).symm
    · rw [h₁]
      exact precompTransformation_fst_comp _
  right_triangle := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
    refine ⟨precompTransformation Z.obj σ,
      (whiskerLeft_precompTransformation _ _).trans ?_,
      (whiskerLeft_precompTransformation _ _).trans ?_,
      (whiskerLeft_precompTransformation _ _).trans ?_⟩
    · rw [h₂]
      exact (whiskerRight_precompTransformation _ _).symm
    · rw [h₀]
      exact (precompTransformation_comp _ _).symm
    · rw [h₁]
      exact precompTransformation_fst_comp _

end Exponential

section TwoCategory

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {C D E : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- The adjunction of the homotopy 2-category of quasicategories given by an adjunction: its
unit and counit are the classes of the unit and the counit. -/
noncomputable def toBicategory (adj : Adjunction F G) : Bicategory.Adjunction F G where
  unit := twoCell adj.unit adj.ι₀_unit adj.ι₁_unit
  counit := twoCell adj.counit adj.ι₀_counit adj.ι₁_counit
  left_triangle := (leftZigzag_twoCell_iff _ _ _ _ _ _).2 adj.left_triangle
  right_triangle := (rightZigzag_twoCell_iff _ _ _ _ _ _).2 adj.right_triangle

/-- Every adjunction of the homotopy 2-category of quasicategories comes from an adjunction, with
representatives of its unit and its counit. -/
theorem exists_toBicategory_eq (adj : Bicategory.Adjunction F G) :
    ∃ adj' : Adjunction F G, toBicategory adj' = adj := by
  obtain ⟨η, ε, hl, hr⟩ := adj
  obtain ⟨u, u₀, u₁, rfl⟩ := exists_twoCell_eq η
  obtain ⟨c, c₀, c₁, rfl⟩ := exists_twoCell_eq ε
  exact ⟨{ unit := u
           counit := c
           ι₀_unit := u₀
           ι₁_unit := u₁
           ι₀_counit := c₀
           ι₁_counit := c₁
           left_triangle := (leftZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1 hl
           right_triangle := (rightZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1 hr }, rfl⟩

/-- Adjunctions between quasicategories are the adjunctions of their homotopy 2-category. -/
theorem nonempty_adjunction_iff_bicategory :
    Nonempty (Adjunction F G) ↔ Nonempty (Bicategory.Adjunction F G) :=
  ⟨fun ⟨adj⟩ => ⟨toBicategory adj⟩,
    fun ⟨adj⟩ => (exists_toBicategory_eq adj).elim fun adj' _ => ⟨adj'⟩⟩

/-- Adjunctions compose. -/
theorem nonempty_adjunction_comp {F' : D ⟶ E} {G' : E ⟶ D} (adj : Adjunction F G)
    (adj' : Adjunction F' G') : Nonempty (Adjunction (F ≫ F') (G' ≫ G)) :=
  nonempty_adjunction_iff_bicategory.2 ⟨(toBicategory adj).comp (toBicategory adj')⟩

/-- An adjunction is an adjoint equivalence exactly when its unit and its counit are
isomorphisms of the homotopy 2-category of quasicategories. -/
theorem isAdjointEquivalence_iff_isIso (adj : Adjunction F G) :
    adj.IsAdjointEquivalence ↔
      IsIso (toBicategory adj).unit ∧ IsIso (toBicategory adj).counit :=
  ⟨fun h => ⟨isIso_twoCell _ _ _ h.1, isIso_twoCell _ _ _ h.2⟩, fun ⟨hu, hc⟩ =>
    ⟨@isInvertibleTransformation_of_isIso_twoCell _ _ _ _ adj.unit adj.ι₀_unit adj.ι₁_unit hu,
      @isInvertibleTransformation_of_isIso_twoCell _ _ _ _ adj.counit adj.ι₀_counit adj.ι₁_counit
        hc⟩⟩

/-- An equivalence can be promoted to an adjoint equivalence by changing one of its 2-cells: an
isomorphism from the identity to `F ≫ G` and one from `G ≫ F` to the identity give an adjoint
equivalence with the given unit. -/
theorem exists_isAdjointEquivalence_of_iso (η : 𝟙 C ≅ F ≫ G) (ε : G ≫ F ≅ 𝟙 D) :
    ∃ adj : Adjunction F G, adj.IsAdjointEquivalence ∧ (toBicategory adj).unit = η.hom := by
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  obtain ⟨adj, hadj⟩ := exists_toBicategory_eq
    (⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩ :
      Bicategory.Adjunction F G)
  have hu : twoCell adj.unit adj.ι₀_unit adj.ι₁_unit = η.hom :=
    congrArg Bicategory.Adjunction.unit hadj
  have hc : twoCell adj.counit adj.ι₀_counit adj.ι₁_counit = e.counit.hom :=
    congrArg Bicategory.Adjunction.counit hadj
  have : IsIso (twoCell adj.unit adj.ι₀_unit adj.ι₁_unit) :=
    ⟨η.inv, (congrArg (· ≫ η.inv) hu).trans η.hom_inv_id,
      (congrArg (η.inv ≫ ·) hu).trans η.inv_hom_id⟩
  have : IsIso (twoCell adj.counit adj.ι₀_counit adj.ι₁_counit) :=
    ⟨e.counit.inv, (congrArg (· ≫ e.counit.inv) hc).trans e.counit.hom_inv_id,
      (congrArg (e.counit.inv ≫ ·) hc).trans e.counit.inv_hom_id⟩
  exact ⟨adj, ⟨isInvertibleTransformation_of_isIso_twoCell adj.unit adj.ι₀_unit adj.ι₁_unit,
    isInvertibleTransformation_of_isIso_twoCell adj.counit adj.ι₀_counit adj.ι₁_counit⟩, hu⟩

/-- Every equivalence of quasicategories is the left adjoint of an adjoint equivalence. -/
theorem exists_isAdjointEquivalence_of_isEquivalence_qcat (h : IsEquivalence F.hom) :
    ∃ (G : D ⟶ C) (adj : Adjunction F G), adj.IsAdjointEquivalence := by
  obtain ⟨-, -, g, ⟨u, u₀, u₁, hu⟩, c, c₀, c₁, hc⟩ := h
  let G : D ⟶ C := ObjectProperty.homMk g
  have hu' := isIso_twoCell (f := 𝟙 C) (g := F ≫ G) u u₀ u₁ hu
  have hc' := isIso_twoCell (f := G ≫ F) (g := 𝟙 D) c c₀ c₁ hc
  obtain ⟨⟨u', hu₁, hu₂⟩⟩ := hu'
  obtain ⟨⟨c', hc₁, hc₂⟩⟩ := hc'
  obtain ⟨adj, hadj, -⟩ := exists_isAdjointEquivalence_of_iso (F := F) (G := G)
    ⟨twoCell u u₀ u₁, u', hu₁, hu₂⟩ ⟨twoCell c c₀ c₁, c', hc₁, hc₂⟩
  exact ⟨G, adj, hadj⟩

end TwoCategory

section Natural

/-- The quasicategory `K(ℤ/2, 1) × K(ℤ/2, 2)` of pairs of cocycles. -/
def loopQCat : SSet.QCat.{0} := ⟨LoopTwist.space, inferInstance⟩

/-- The vertex of the pairs of cocycles. -/
def loopVertex : LoopTwist.space _⦋0⦌ :=
  SSet.yonedaEquiv (CartesianMonoidalCategory.lift (cocycleSpace.lift 0 coboundary_zero)
    (cocycleSpace.lift 0 coboundary_zero))

/-- The twist is constant at every vertex, so with the constant unit it satisfies the triangle
equalities vertex by vertex, but it is not the counit of such an adjunction: the equalities
fail as equalities of natural transformations. -/
theorem counit_ne_twist (adj : Adjunction (𝟙 loopQCat) (𝟙 loopQCat))
    (h : adj.unit = fst _ _) : adj.counit ≠ LoopTwist.twist := by
  intro h'
  obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
  refine LoopTwist.isEmpty_prism ⟨σ, h₂.trans ?_, h₀.trans ?_, h₁.trans ?_⟩
  · rw [h]
    exact Category.comp_id _
  · rw [h']
    exact congrArg (· ≫ LoopTwist.twist) (MonoidalCategory.id_whiskerRight _ _) |>.trans
      (Category.id_comp _)
  · exact Category.comp_id _

/-- The twist is both the unit and the counit of an adjunction of the identity with itself: it is
homotopic to its own inverse. -/
theorem exists_adjunction_twist : ∃ adj : Adjunction (𝟙 loopQCat) (𝟙 loopQCat),
    adj.unit = LoopTwist.twist ∧ adj.counit = LoopTwist.twist := by
  obtain ⟨h₂, h₀, h₁⟩ := LoopTwist.whiskerLeft_δ_twistMap
  have hl : ((𝟙 loopQCat : loopQCat ⟶ loopQCat).hom ▷ Δ[1]) ≫ LoopTwist.twist =
      LoopTwist.twist :=
    (congrArg (· ≫ LoopTwist.twist) (MonoidalCategory.id_whiskerRight _ _)).trans
      (Category.id_comp _)
  exact ⟨{ unit := LoopTwist.twist
           counit := LoopTwist.twist
           ι₀_unit := LoopTwist.ι₀_twist
           ι₁_unit := LoopTwist.ι₁_twist.trans (Category.comp_id _).symm
           ι₀_counit := LoopTwist.ι₀_twist.trans (Category.comp_id _).symm
           ι₁_counit := LoopTwist.ι₁_twist
           left_triangle := ⟨LoopTwist.twistMap 2, h₂.trans (Category.comp_id _).symm,
             h₀.trans hl.symm, h₁.trans (Category.comp_id _).symm⟩
           right_triangle := ⟨LoopTwist.twistMap 2, h₂.trans hl.symm,
             h₀.trans (Category.comp_id _).symm, h₁.trans (Category.comp_id _).symm⟩ },
    rfl, rfl⟩

end Natural

section Product

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- The product of two quasicategories. -/
def prodQCat (C E : SSet.QCat.{u}) : SSet.QCat.{u} :=
  ⟨C.obj ⊗ E.obj,
    { hornFilling' := fun n i σ₀ h0 hn => by
        have := C.property
        have := E.property
        obtain ⟨a, ha⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ fst _ _)
        obtain ⟨b, hb⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ snd _ _)
        exact ⟨lift a b, CartesianMonoidalCategory.hom_ext _ _
          (by rw [Category.assoc, lift_fst, ha]) (by rw [Category.assoc, lift_snd, hb])⟩ }⟩

/-- The product of a functor with the identity of a quasicategory. -/
def prodQCatMap (F : C ⟶ D) (E : SSet.QCat.{u}) : prodQCat C E ⟶ prodQCat D E :=
  ObjectProperty.homMk (F.hom ▷ E.obj)

/-- A transformation, extended by the identity of a factor. -/
def prodTransformation {X Y S : SSet.{u}} (h : X ⊗ S ⟶ Y) (E : SSet.{u}) :
    (X ⊗ E) ⊗ S ⟶ Y ⊗ E :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ h) (fst _ _ ≫ snd _ _)

/-- Restricting an extended transformation along a map into the parameters. -/
theorem whiskerLeft_prodTransformation {X Y S T : SSet.{u}} (j : T ⟶ S) (h : X ⊗ S ⟶ Y)
    (E : SSet.{u}) :
    ((X ⊗ E) ◁ j) ≫ prodTransformation h E = prodTransformation ((X ◁ j) ≫ h) E := by
  ext m p <;> rfl

/-- The end of an extended transformation is the product with the end. -/
theorem lift_const_prodTransformation {X Y S : SSet.{u}} (v : S _⦋0⦌) (h : X ⊗ S ⟶ Y)
    (E : SSet.{u}) :
    lift (𝟙 _) (SSet.const v) ≫ prodTransformation h E = (lift (𝟙 X) (SSet.const v) ≫ h) ▷ E := by
  ext m p <;> rfl

/-- An extended transformation followed by a map on the first factor. -/
theorem prodTransformation_comp {X Y Z S : SSet.{u}} (h : X ⊗ S ⟶ Y) (f : Y ⟶ Z)
    (E : SSet.{u}) : prodTransformation h E ≫ (f ▷ E) = prodTransformation (h ≫ f) E := by
  ext m p <;> rfl

/-- A map on the first factor followed by an extended transformation. -/
theorem whiskerRight_prodTransformation {X Y Z S : SSet.{u}} (f : X ⟶ Y) (h : Y ⊗ S ⟶ Z)
    (E : SSet.{u}) :
    ((f ▷ E) ▷ S) ≫ prodTransformation h E = prodTransformation ((f ▷ S) ≫ h) E := by
  ext m p <;> rfl

/-- The extension of a constant transformation is constant. -/
theorem prodTransformation_fst_comp {X Y S : SSet.{u}} (f : X ⟶ Y) (E : SSet.{u}) :
    prodTransformation (fst X S ≫ f) E = fst _ _ ≫ (f ▷ E) := by
  ext m p <;> rfl

/-- An adjunction times the identity of a quasicategory is an adjunction. -/
noncomputable def prodId (adj : Adjunction F G) (E : SSet.QCat.{u}) :
    Adjunction (prodQCatMap F E) (prodQCatMap G E) where
  unit := prodTransformation adj.unit E.obj
  counit := prodTransformation adj.counit E.obj
  ι₀_unit := (lift_const_prodTransformation _ _ _).trans
    ((congrArg (· ▷ E.obj) adj.ι₀_unit).trans (MonoidalCategory.id_whiskerRight _ _))
  ι₁_unit := (lift_const_prodTransformation _ _ _).trans
    ((congrArg (· ▷ E.obj) adj.ι₁_unit).trans (MonoidalCategory.comp_whiskerRight _ _ _))
  ι₀_counit := (lift_const_prodTransformation _ _ _).trans
    ((congrArg (· ▷ E.obj) adj.ι₀_counit).trans (MonoidalCategory.comp_whiskerRight _ _ _))
  ι₁_counit := (lift_const_prodTransformation _ _ _).trans
    ((congrArg (· ▷ E.obj) adj.ι₁_counit).trans (MonoidalCategory.id_whiskerRight _ _))
  left_triangle := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
    refine ⟨prodTransformation σ E.obj, (whiskerLeft_prodTransformation _ _ _).trans ?_,
      (whiskerLeft_prodTransformation _ _ _).trans ?_,
      (whiskerLeft_prodTransformation _ _ _).trans ?_⟩
    · rw [h₂]
      exact (prodTransformation_comp _ _ _).symm
    · rw [h₀]
      exact (whiskerRight_prodTransformation _ _ _).symm
    · rw [h₁]
      exact prodTransformation_fst_comp _ _
  right_triangle := by
    obtain ⟨τ, h₂, h₀, h₁⟩ := adj.right_triangle
    refine ⟨prodTransformation τ E.obj, (whiskerLeft_prodTransformation _ _ _).trans ?_,
      (whiskerLeft_prodTransformation _ _ _).trans ?_,
      (whiskerLeft_prodTransformation _ _ _).trans ?_⟩
    · rw [h₂]
      exact (whiskerRight_prodTransformation _ _ _).symm
    · rw [h₀]
      exact (prodTransformation_comp _ _ _).symm
    · rw [h₁]
      exact prodTransformation_fst_comp _ _

/-- The pairs of cocycles, times the natural numbers: an adjunction between quasicategories with
non-trivial higher homotopy that is no adjoint equivalence. -/
theorem exists_adjunction_loopQCat_prod_nat :
    ∃ adj : Adjunction
        (prodQCatMap (nerveQCatMap ((Functor.const PUnit.{1}).obj (0 : ℕ))) loopQCat)
        (prodQCatMap (nerveQCatMap ((Functor.const ℕ).obj PUnit.unit)) loopQCat),
      ¬ adj.IsAdjointEquivalence := by
  obtain ⟨adj⟩ := nonempty_adjunction_zero_nat
  refine ⟨prodId adj loopQCat, fun h => not_isAdjointEquivalence_zero_nat adj ⟨?_, ?_⟩⟩
  · intro k
    exact isInvertibleEdge_of_edge_eq rfl
      (EquivalenceSanity.isInvertibleEdge_map (h.1 (k, loopVertex)) (fst _ _))
  · intro k
    exact isInvertibleEdge_of_edge_eq rfl
      (EquivalenceSanity.isInvertibleEdge_map (h.2 (k, loopVertex)) (fst _ _))

end Product

end AdjunctionSanity

end InfinityCat
