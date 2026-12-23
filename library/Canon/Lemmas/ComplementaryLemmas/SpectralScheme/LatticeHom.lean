import Canon.AlgebraicTopology.Quasicategory.CommMon
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Homomorphisms from lattices to a commutative group object

For a commutative group object `G` of a category with finite products and a lattice `Λ`, the
homomorphisms from `Λ` to `G` are the points of an object `Hom(Λ, G)`, which is isomorphic to a
power of `G`. The functor `Λ ↦ Hom(Λ, G)` turns direct sums of lattices into products.

## Main definitions

* `ComplementaryLemmas.SpectralScheme.latticeHom`: the functor `Λ ↦ Hom(Λ, G)`.
* `ComplementaryLemmas.SpectralScheme.latticeHomOne`: for a lattice of rank one it is `G`.
-/

universe v u

open CategoryTheory Limits Opposite MonObj

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C] (G : C)
  [GrpObj G] [IsCommMonObj G]

/-- The groups of points of a commutative group object. -/
def pointGroups : Cᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj T := .of (Additive (T.unop ⟶ G))
  map f := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    { toFun x := f.unop ≫ x
      map_one' := comp_one _
      map_mul' := comp_mul _ })
  map_id _ := AddCommGrpCat.ext fun _ => Category.id_comp _
  map_comp _ _ := AddCommGrpCat.ext fun _ => Category.assoc _ _ _

/-- The homomorphisms from lattices to the groups of points. -/
def latticePoints : AbLattice.{v}ᵒᵖ ⥤ Cᵒᵖ ⥤ Type v :=
  (ObjectProperty.ι _).op ⋙ coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (pointGroups G)

instance : PreservesFiniteProducts (latticePoints G) where
  preserves _ := preservesLimitsOfShape_of_evaluation _ _ fun T => by
    have := preservesFiniteProducts_op
      (ObjectProperty.ι fun A : AddCommGrpCat.{v} => AddCommGroup.IsLattice A)
    exact inferInstanceAs (PreservesLimitsOfShape _
      ((ObjectProperty.ι _).op ⋙ yoneda.obj ((pointGroups G).obj T)))

/-- The value of a homomorphism at an element of the lattice. -/
def latticePointsEval (L : AbLattice.{v}ᵒᵖ) (x : L.unop.obj) :
    (latticePoints G).obj L ⟶ yoneda.obj G where
  app _ := ↾fun φ => (φ.hom x).toMul
  naturality _ _ _ := rfl

theorem isIso_latticePointsEval {L : AbLattice.{v}ᵒᵖ} {I : Type*} [Unique I]
    (b : Module.Basis I ℤ L.unop.obj) : IsIso (latticePointsEval G L (b default)) := by
  have h (T : Cᵒᵖ) : IsIso ((latticePointsEval G L (b default)).app T) :=
    (isIso_iff_bijective _).2
      ⟨fun φ ψ h => AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective (b.ext fun i => by
          rw [Unique.eq_default i]
          exact h)),
        fun x => ⟨AddCommGrpCat.ofHom
          (b.constr ℤ (M' := Additive (T.unop ⟶ G)) fun _ => .ofMul x).toAddMonoidHom,
          b.constr_basis ℤ (M' := Additive (T.unop ⟶ G)) _ default⟩⟩
  exact NatIso.isIso_of_isIso_app _

variable [HasFiniteProducts C]

theorem exists_iso_latticePoints (L : AbLattice.{v}ᵒᵖ) :
    ∃ n, Nonempty (yoneda.obj (∏ᶜ fun _ : Fin n => G) ≅ (latticePoints G).obj L) := by
  obtain ⟨n, ⟨e⟩⟩ := L.unop.property
  let b : Module.Basis (Fin n) ℤ L.unop.obj := .ofEquivFun e.toIntLinearEquiv
  let f : (latticePoints G).obj L ⟶ yoneda.obj (∏ᶜ fun _ : Fin n => G) :=
    { app T := ↾fun φ => Pi.lift fun i => (φ.hom (b i)).toMul
      naturality T U g := ConcreteCategory.ext_apply fun φ => Pi.hom_ext _ _ fun i => by
        refine (Pi.lift_π _ i).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        exact congrArg (g.unop ≫ ·) (Pi.lift_π (fun i => (φ.hom (b i)).toMul) i).symm }
  have h (T : Cᵒᵖ) : IsIso (f.app T) := (isIso_iff_bijective _).2
    ⟨fun φ ψ h => AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective (b.ext fun i =>
        (Pi.lift_π _ i).symm.trans ((congrArg (· ≫ Pi.π _ i) h).trans (Pi.lift_π _ i)))),
      fun x => ⟨AddCommGrpCat.ofHom
        (b.constr ℤ (M' := Additive (T.unop ⟶ G)) fun i => .ofMul (x ≫ Pi.π _ i)).toAddMonoidHom,
        Pi.hom_ext _ _ fun i => (Pi.lift_π _ i).trans
          (b.constr_basis ℤ (M' := Additive (T.unop ⟶ G)) _ i)⟩⟩
  have : IsIso f := NatIso.isIso_of_isIso_app f
  exact ⟨n, ⟨(asIso f).symm⟩⟩

theorem latticePoints_mem_essImage (L : AbLattice.{v}ᵒᵖ) :
    yoneda.essImage ((latticePoints G).obj L) := by
  obtain ⟨n, h⟩ := exists_iso_latticePoints G L
  exact ⟨_, h⟩

/-- The functor `Λ ↦ Hom(Λ, G)` on lattices. -/
def latticeHom : AbLattice.{v}ᵒᵖ ⥤ C :=
  Functor.essImage.liftFunctor (latticePoints G) yoneda (latticePoints_mem_essImage G)

/-- The points of `Hom(Λ, G)`. -/
def latticeHomIso : latticeHom G ⋙ yoneda ≅ latticePoints G :=
  Functor.essImage.liftFunctorCompIso _ _ _

instance : PreservesFiniteProducts (latticeHom G) :=
  have : PreservesFiniteProducts (latticeHom G ⋙ yoneda) :=
    ⟨fun _ => preservesLimitsOfShape_of_natIso (latticeHomIso G).symm⟩
  preservesFiniteProducts_of_reflects_of_preserves _ yoneda

theorem exists_iso_latticeHom (L : AbLattice.{v}ᵒᵖ) :
    ∃ n, Nonempty ((∏ᶜ fun _ : Fin n => G) ≅ (latticeHom G).obj L) := by
  obtain ⟨n, ⟨e⟩⟩ := exists_iso_latticePoints G L
  exact ⟨n, ⟨yoneda.preimageIso (e ≪≫ ((latticeHomIso G).app L).symm)⟩⟩

section

variable {G} {L : AbLattice.{v}ᵒᵖ} {I : Type*} [Unique I] (b : Module.Basis I ℤ L.unop.obj)

/-- For a lattice of rank one, `Hom(Λ, G)` is `G`. -/
def latticeHomOne : (latticeHom G).obj L ≅ G :=
  yoneda.preimageIso ((latticeHomIso G).app L ≪≫ @asIso _ _ _ _ _ (isIso_latticePointsEval G b))

theorem latticeHom_map_comp {M : AbLattice.{v}ᵒᵖ} {f : M ⟶ L}
    (hf : f.unop.hom.hom (b default) = 0) :
    (latticeHom G).map f ≫ (latticeHomOne b).hom = CartesianMonoidalCategory.toUnit _ ≫ η[G] := by
  have h : yoneda.map ((latticeHom G).map f ≫ (latticeHomOne b).hom) =
      (latticeHomIso G).hom.app M ≫ (latticePoints G).map f ≫
        latticePointsEval G L (b default) := by
    rw [yoneda.map_comp, latticeHomOne, Functor.preimageIso_hom, yoneda.map_preimage]
    exact (latticeHomIso G).hom.naturality_assoc f _
  refine (Category.id_comp _).symm.trans
    ((types_congr_hom (NatTrans.congr_app h (op _)) (𝟙 _)).trans ?_)
  let φ : M.unop.obj ⟶ (pointGroups G).obj (op ((latticeHom G).obj M)) :=
    ((latticeHomIso G).hom.app M).app _ (𝟙 _)
  exact congrArg Additive.toMul ((congrArg φ.hom hf).trans (map_zero φ.hom))

end

end ComplementaryLemmas.SpectralScheme
