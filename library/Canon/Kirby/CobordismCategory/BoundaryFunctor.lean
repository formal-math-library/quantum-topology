/-
The front boundary functor from 2-handlebodies to relative cobordisms.
-/
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Lemmas.StatementNotions.RelativeCobordism.FrontBoundary

/-!
# The front boundary functor

A 4-dimensional relative 2-handlebody is sent to its front boundary, a 3-dimensional relative
cobordism.  Its Kirby tangles present this cobordism, and so does every Kirby tangle that is front
boundary equivalent to one of them.  So the functor passes through the category of Kirby tangles up
to front boundary equivalence.  It takes the braiding of 2-handlebodies to that of relative
cobordisms, in which the identity cobordisms of two surfaces change places.

## Main definitions

* `Kirby.CobordismCat`: the category of relative cobordisms, braided monoidal.
* `Kirby.tangleCobordism`: the relative cobordism that a class of Kirby tangles presents.
* `Kirby.boundaryFunctor`: the front boundary functor, braided monoidal.
-/

open CategoryTheory MonoidalCategory StatementNotions

noncomputable section

namespace Kirby

/-- The classes of relative cobordisms between the surfaces `F_g`, with gluing and with boundary
connected sum. -/
@[instance_reducible] def cobordismBundle :
    Σ' (C : Type) (_ : Category.{1} C), MonoidalCategory C :=
  ⟨RelativeCobordismCat, RelativeCobordismCat.str, RelativeCobordismCat.monoidalCategory⟩

/-- The category `3Cob` of connected 3-dimensional relative cobordisms.  It is equivalent to that of
admissible Kirby tangles up to front boundary equivalence: `Kirby.isEquivalence_tangleCobordism`.
Its objects are the compact connected oriented surfaces `F_g` with one boundary circle, one for each
genus `g`, and a morphism from `F_s` to `F_t` is a class of relative cobordisms with `F_s` at the
bottom and `F_t` at the top.  These are the classes of the compact connected oriented 3-manifolds
between the surfaces up to homeomorphism, composed by gluing
(`Kirby.CobordismCat.exists_cobordism_class`).  Boundary connected sum makes it monoidal.  It is
`StatementNotions.RelativeCobordismCat`, as a type with instances.  The relative 2-handlebodies that
these cobordisms bound are the morphisms of `Kirby.HandlebodyCat`:
`Kirby.HandlebodyCat.exists_handlebody_class`.

See more: bbrp-algebraic-presentation-4 p.42
See more: bbrp-algebraic-presentation-4 p.40
Convention: as for `StatementNotions.RelativeCobordismCat`: objects are given by their genera, the associators and the unitors are identities of equal genera, and cobordisms are topological manifolds, which in dimension 3 are the same as smooth ones. -/
def CobordismCat : Type :=
  cobordismBundle.1

/-- The composite `M ≫ N` is `N` glued on top of `M`. -/
instance cobordismCategory : Category CobordismCat :=
  cobordismBundle.2.1

/-- Boundary connected sum of cobordisms. -/
instance cobordismMonoidal : MonoidalCategory CobordismCat :=
  cobordismBundle.2.2

section Tangles

variable {X Y : CategoryTheory.Quotient boundaryRel}

/-- All Kirby tangles in a class up to front boundary equivalence present one relative cobordism. -/
theorem existsUnique_tangleCobordism (M : X ⟶ Y) :
    ∃! x : RelativeCobordismCat.of X.as.genus ⟶ RelativeCobordismCat.of Y.as.genus,
      ∀ W : X.as ⟶ Y.as, KirbyTangleCat.boundaryFunctor.map W = M →
        ∀ D, KirbyTangleCat.homMk D = HandlebodyCat.tangle W → PresentsCobordism D x := by
  obtain ⟨W, rfl⟩ := KirbyTangleCat.boundaryFunctor.map_surjective M
  obtain ⟨x, hx⟩ := IsFrontBoundary.exists_forall_of W
  refine ⟨x, fun V h D hD => hx V ?_ D (IsFrontBoundary.mem_representatives hD), fun y hy => ?_⟩
  · exact (CategoryTheory.Quotient.functor_map_eq_iff boundaryRel _ _).1 h.symm
  · exact IsFrontBoundary.Of.unique (f := W) (fun D hD => hy W rfl D hD.2)
      (hx W (boundaryRel_congruence.equivalence.refl W))

theorem isFrontBoundary_choose {X Y : HandlebodyCat} (W : X ⟶ Y) : IsFrontBoundary.Of W
    (existsUnique_tangleCobordism (KirbyTangleCat.boundaryFunctor.map W)).choose :=
  fun D hD => (existsUnique_tangleCobordism _).choose_spec.1 W rfl D hD.2

/-- The functor `3KT ⥤ 3Cob`: a class of Kirby tangles up to front boundary equivalence goes to the
relative cobordism that they present. -/
def tangleCobordism : CategoryTheory.Quotient boundaryRel ⥤ CobordismCat where
  obj X := RelativeCobordismCat.of X.as.genus
  map M := (existsUnique_tangleCobordism M).choose
  map_id X := (isFrontBoundary_choose (𝟙 X.as)).unique (IsFrontBoundary.of_id X.as)
  map_comp M N := by
    obtain ⟨W, rfl⟩ := KirbyTangleCat.boundaryFunctor.map_surjective M
    obtain ⟨V, rfl⟩ := KirbyTangleCat.boundaryFunctor.map_surjective N
    exact (isFrontBoundary_choose (W ≫ V)).unique
      ((isFrontBoundary_choose W).comp (isFrontBoundary_choose V))

end Tangles

section Braiding

open FurtherTheory

attribute [local instance] CategoryTheory.Quotient.monoidalCategory
  CategoryTheory.Quotient.braidedCategory

/-- When the identity cobordisms of two surfaces change places, the first passing in front, they
form one morphism of `3Cob`. -/
theorem existsUnique_crossing (X Y : CobordismCat) :
    ∃! c : X ⊗ Y ⟶ Y ⊗ X, IsCobordismBraiding X Y c :=
  let ⟨c, _, hc⟩ := IsFrontBoundary.exists_of_braiding (HandlebodyCat.mk X) (HandlebodyCat.mk Y)
  ⟨c, hc, fun _ hd => IsFrontBoundary.isCobordismBraiding_unique hd hc⟩

/-- The crossing of two bundles of strands presents this morphism. -/
theorem tangleCobordism_map_braiding (X Y : HandlebodyCat) :
    tangleCobordism.map (β_ (CategoryTheory.Quotient.mk (r := boundaryRel) X) ⟨Y⟩).hom =
      (existsUnique_crossing X.genus Y.genus).choose := by
  obtain ⟨c, hc, h⟩ := IsFrontBoundary.exists_of_braiding X Y
  exact ((isFrontBoundary_choose _).unique hc).trans
    ((existsUnique_crossing X.genus Y.genus).choose_spec.2 c h)

/-- The exchange of two surfaces: their identity cobordisms change places, the first passing in
front.  The inverse crossing of two bundles of strands presents its inverse. -/
def exchangeCobordism (X Y : CobordismCat) : X ⊗ Y ≅ Y ⊗ X where
  hom := (existsUnique_crossing X Y).choose
  inv := tangleCobordism.map (β_ (CategoryTheory.Quotient.mk (r := boundaryRel)
    (HandlebodyCat.mk X)) ⟨HandlebodyCat.mk Y⟩).inv
  hom_inv_id := (congrArg (· ≫ _) (tangleCobordism_map_braiding ⟨X⟩ ⟨Y⟩).symm).trans
    (tangleCobordism.mapIso (β_ _ _)).hom_inv_id
  inv_hom_id := (congrArg (_ ≫ ·) (tangleCobordism_map_braiding ⟨X⟩ ⟨Y⟩).symm).trans
    (tangleCobordism.mapIso (β_ _ _)).inv_hom_id

theorem isCobordismBraiding_exchangeCobordism (s t : ℕ) : IsCobordismBraiding s t
    (exchangeCobordism (RelativeCobordismCat.of s) (RelativeCobordismCat.of t)).hom :=
  (existsUnique_crossing s t).choose_spec.1

theorem exists_braiding_eq :
    ∃ h : BraidedCategory CobordismCat, h.braiding = exchangeCobordism :=
  IsFrontBoundary.exists_braidedCategory_eq isCobordismBraiding_exchangeCobordism

/-- The braiding of relative cobordisms: the identity cobordisms of two surfaces change places, and
that of the first surface passes in front.  The crossing cobordisms of two surfaces have one class,
and this is the braiding: `Kirby.eq_braiding_iff`.  It is no symmetry: two surfaces that pass once
round each other form an identity cobordism only if one of them is a disc
(`Kirby.braiding_comp_braiding_eq_id_iff`).

See more: habiro-claspers p.63
Convention: cobordisms are read upwards, and in a positive crossing the strand from the lower left to the upper right is in front, as for `FurtherTheory.IsCobordismBraiding`. -/
instance cobordismBraided : BraidedCategory CobordismCat where
  braiding := exchangeCobordism
  braiding_naturality_right X _ _ f :=
    let ⟨h, e⟩ := exists_braiding_eq
    e ▸ h.braiding_naturality_right X f
  braiding_naturality_left f Z :=
    let ⟨h, e⟩ := exists_braiding_eq
    e ▸ h.braiding_naturality_left f Z
  hexagon_forward X Y Z :=
    let ⟨h, e⟩ := exists_braiding_eq
    e ▸ h.hexagon_forward X Y Z
  hexagon_reverse X Y Z :=
    let ⟨h, e⟩ := exists_braiding_eq
    e ▸ h.hexagon_reverse X Y Z

end Braiding

section Boundary

variable {X Y : HandlebodyCat}

/-- The relative cobordism that the Kirby tangles of a 2-handlebody present. -/
abbrev classBoundary : HandlebodyCat ⥤ CobordismCat :=
  KirbyTangleCat.boundaryFunctor ⋙ tangleCobordism

theorem classBoundary_map_eq {W : X ⟶ Y}
    {x : RelativeCobordismCat.of X.genus ⟶ RelativeCobordismCat.of Y.genus}
    (h : IsFrontBoundary.Of W x) : classBoundary.map W = x :=
  (isFrontBoundary_choose W).unique h

/-- The front boundary functor `∂ : 4HB ⥤ 3Cob`, a braided monoidal functor.  A relative
2-handlebody with smooth attaching maps goes to the front boundary of the 4-dimensional handlebody
built on its framed tangle: `Kirby.boundaryFunctor_map_handlebody_eq_iff`.  The functor keeps genera
and takes a 2-handlebody to its front boundary, the relative cobordism that its Kirby tangles
present.
The front boundary of a boundary connected sum is compared with the sum of the front boundaries by
the identity.

The domain consists of the classes of admissible Kirby tangles.  Relative 2-handlebodies with smooth
attaching maps, up to isotopies, cancelling pairs and handle slides, have these classes, with gluing
and boundary connected sum: `Kirby.HandlebodyCat.exists_handlebody_class`.

See more: bbrp-algebraic-presentation-4 p.43
See more: bbrp-algebraic-presentation-4 p.44
See more: piergallini-bobtcheva-four-dimensional-2 p.164
Convention: that `∂` is a quotient functor is a property, proved in `Kirby.boundaryFunctor_full`: every relative cobordism is a front boundary. `4HB` is given through `4KT`, to which the source shows it equivalent, so `∂` is the composite `4KT → 3KT → 3Cob` of p. 44: the quotient by front boundary equivalence, then the cobordism that a class of tangles presents. -/
def boundaryFunctor : BraidedFunctor HandlebodyCat CobordismCat where
  toFunctor := classBoundary
  braided :=
    { Functor.CoreMonoidal.toMonoidal
      { εIso := Iso.refl (𝟙_ CobordismCat)
        μIso := fun X Y => Iso.refl (classBoundary.obj X ⊗ classBoundary.obj Y)
        μIso_hom_natural_left := fun W Z => by
          rw [classBoundary_map_eq ((isFrontBoundary_choose W).whiskerRight Z)]
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        μIso_hom_natural_right := fun Z W => by
          rw [classBoundary_map_eq ((isFrontBoundary_choose W).whiskerLeft Z)]
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        associativity := fun X Y Z => IsFrontBoundary.strict_associativity
          (classBoundary_map_eq (IsFrontBoundary.of_associator X Y Z))
        left_unitality := fun X => IsFrontBoundary.strict_left_unitality
          (classBoundary_map_eq (IsFrontBoundary.of_leftUnitor X))
        right_unitality := fun X => IsFrontBoundary.strict_right_unitality
          (classBoundary_map_eq (IsFrontBoundary.of_rightUnitor X)) } with
      braided := fun X Y => (Category.id_comp _).trans
        ((tangleCobordism_map_braiding X Y).trans (Category.comp_id _).symm) }

/-- The front boundary functor is braided monoidal: it takes boundary connected sums to boundary
connected sums, and the braiding of 2-handlebodies to that of relative cobordisms. It is the only
one whose comparison maps are identities: `Kirby.eq_boundaryFunctor_braided_iff`.

See more: bbrp-algebraic-presentation-4 p.44
Convention: the source says this of Kirby tangles up to front boundary equivalence, which stand for the relative cobordisms that they present. -/
instance boundaryFunctor_braided : boundaryFunctor.toFunctor.Braided :=
  boundaryFunctor.braided

/-- Front boundary equivalent 2-handlebodies have the same front boundary. -/
theorem boundaryFunctor_map_eq_of_boundaryRel {W W' : X ⟶ Y} (h : boundaryRel W W') :
    boundaryFunctor.map W = boundaryFunctor.map W' :=
  congrArg tangleCobordism.map (CategoryTheory.Quotient.sound boundaryRel h)

end Boundary

end Kirby

end
