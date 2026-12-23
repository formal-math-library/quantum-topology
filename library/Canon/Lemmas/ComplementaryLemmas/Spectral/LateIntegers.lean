import Canon.Lemmas.ComplementaryLemmas.Quasicategory.AbelianGroupsSmall
import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.LateValues
import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.SmallValues
import Canon.Lemmas.ComplementaryLemmas.Spectral.FunctorStacks
import Canon.Lemmas.ComplementaryLemmas.Spectral.LatticeFunctors

/-!
# Two strict abelian varieties on `ℕ ∪ {∞}`

We take the elements of `ℕ ∪ {∞}` for algebras and functors to sets for stacks.  The constant group
`ℤ` is a strict abelian variety, and so is the group that is `0` at all `i < ∞` and `ℤ` at `∞`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory MonoidalClosed
noncomputable section

namespace ComplementaryLemmas.Spectral

/-- A preorder stays one when its objects are lifted. -/
instance isThin_lifted {P : Type u} [Preorder P] : Quiver.IsThin (Lifted P) :=
  fun _ _ ↦ ⟨fun _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩

/-- A filtered category stays filtered when its objects are lifted. -/
theorem isFiltered_lifted (P : Type u) [SmallCategory P] [IsFiltered P] :
    IsFiltered (Lifted P) := by
  let F := inducedFunctor (ULift.down : ULift.{u + 1} P → P)
  have : F.EssSurj := ⟨fun i ↦ ⟨⟨i⟩, ⟨Iso.refl i⟩⟩⟩
  have : F.IsEquivalence := {}
  exact IsFiltered.of_equivalence F.asEquivalence.symm

/-- Lifting the objects keeps a category small. -/
theorem small_nerve_lifted (P : Type u) [SmallCategory P] (d : SimplexCategoryᵒᵖ) :
    Small.{u} ((nerve (Lifted P)).obj d) :=
  have : Small.{u} (Lifted P) := inferInstanceAs (Small.{u} (ULift.{u + 1} P))
  small_nerve_obj_of_locallySmall.{u} (Lifted P) d

section Points

variable {I : Type u} [SmallCategory I] (G : I ⥤ AddCommGrpCat.{u})

/-- The homomorphisms from lattices to the values of a functor to abelian groups. -/
def latticePoints : AbLattice.{u}ᵒᵖ ⥤ I ⥤ Type u :=
  (ObjectProperty.ι _).op ⋙ coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj G

/-- Homomorphisms out of a sum of lattices are families of homomorphisms. -/
instance preservesFiniteProducts_latticePoints : PreservesFiniteProducts (latticePoints G) := by
  unfold latticePoints
  infer_instance

/-- The set of points of an abelian group in spaces. -/
abbrev pointSet :
    (abelianGroupObjects infinityCategoryOfSpaces.{u} : SSet.{u + 1}) ⟶ nerve (Type u) :=
  (abelianGroupObjects _).ι ≫ SSet.evalAt _ (nerveEquiv.symm (op (freeLattice.{u} 1))) ≫
    componentsMap

/-- The sets of points of a strict abelian variety. -/
abbrev points : Lifted I ⥤ Type u :=
  (functorPoints I).obj ((latticePoints G).obj (op (freeLattice 1))) ⋙
    DerivedGeometry.discreteKanComplex ⋙ componentsFunctor

/-- The points over `i` are the homomorphisms from `ℤ` to the group at `i`. -/
def pointsEquiv (i : Lifted I) : (points G).obj i ≃ ((freeLattice.{u} 1).obj ⟶ G.obj i.down) :=
  (componentsConstantIso.app _).toEquiv

end Points

namespace LateIntegers

/-- The subgroup of `ℤ` that is `0` for `i < ∞` and `ℤ` for `i = ∞`. -/
def part (i : ℕ∞) : AddSubgroup ℤ where
  carrier := {x | i = ⊤ ∨ x = 0}
  zero_mem' := Or.inr rfl
  add_mem' := by
    rintro x y (h | rfl) (h' | rfl)
    exacts [Or.inl h, Or.inl h, Or.inl h', Or.inr (add_zero 0)]
  neg_mem' := by
    rintro x (h | rfl)
    exacts [Or.inl h, Or.inr neg_zero]

/-- The subgroups grow. -/
theorem part_mono : Monotone part := by
  rintro i j hij x (rfl | hx)
  exacts [Or.inl (top_le_iff.1 hij), Or.inr hx]

/-- The groups `0` for `i < ∞` and `ℤ` for `i = ∞`. -/
def late : ℕ∞ ⥤ AddCommGrpCat.{0} where
  obj i := AddCommGrpCat.of (part i)
  map h := AddCommGrpCat.ofHom (AddSubgroup.inclusion (part_mono (leOfHom h)))

/-- The constant group `ℤ`. -/
def constant : ℕ∞ ⥤ AddCommGrpCat.{0} :=
  (Functor.const ℕ∞).obj (late.obj ⊤)

/-- The inclusion of the natural numbers. -/
def numbers : Lifted ℕ ⥤ Lifted ℕ∞ where
  obj i := ⟨(i.down : ℕ∞)⟩
  map f := InducedCategory.homMk (homOfLE (Nat.cast_le.2 (leOfHom f.hom)))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The natural numbers tend to infinity. -/
def numbersCocone : Cocone numbers where
  pt := ⟨⊤⟩
  ι := { app _ := InducedCategory.homMk (homOfLE le_top)
         naturality _ _ _ := Subsingleton.elim _ _ }

/-- Infinity is the colimit of the natural numbers. -/
def isColimitNumbersCocone : IsColimit numbersCocone where
  desc t := InducedCategory.homMk (homOfLE
    (ENat.eq_top_iff_forall_ge.2 fun m ↦ leOfHom (t.ι.app ⟨m⟩).hom).ge)
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- The points of the constant group do not change. -/
theorem mono_map_points_constant {i j : Lifted ℕ∞} (k : i ⟶ j) :
    Mono ((points constant).map k) := by
  have : IsIso (((functorPoints ℕ∞).obj ((latticePoints constant).obj
      (op (freeLattice 1)))).map k) :=
    inferInstanceAs (IsIso ((coyoneda.obj (op (freeLattice 1).obj)).map (𝟙 (late.obj ⊤))))
  rw [Functor.comp_map]
  infer_instance

/-- The constant group has more than one point. -/
theorem nontrivial_points_constant (i : Lifted ℕ∞) : Nontrivial ((points constant).obj i) := by
  refine (pointsEquiv constant i).nontrivial_congr.2 ?_
  let f : (freeLattice.{0} 1).obj ⟶ constant.obj i.down := AddCommGrpCat.ofHom
    { toFun v := ⟨(v 0).down, Or.inl rfl⟩, map_zero' := rfl, map_add' _ _ := rfl }
  refine ⟨f, 0, fun h ↦ one_ne_zero (α := ℤ) ?_⟩
  exact congrArg (fun φ : (freeLattice.{0} 1).obj ⟶ constant.obj i.down ↦
    (φ (fun _ ↦ ⟨1⟩) : part ⊤).1) h

/-- The late group has one point before infinity. -/
theorem subsingleton_points_late (j : Lifted ℕ) :
    Subsingleton ((points late).obj (numbers.obj j)) := by
  refine (pointsEquiv late _).subsingleton_congr.2 ⟨fun f g ↦ ?_⟩
  ext v
  have h (x : part (numbers.obj j).down) : x.1 = 0 := x.2.resolve_left (ENat.natCast_ne_top _)
  exact Subtype.ext ((h _).trans (h _).symm)

end LateIntegers

end ComplementaryLemmas.Spectral

end
