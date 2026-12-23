/-
Drinfeld categories: the braided monoidal structure that a Drinfeld associator puts on full
subcategories of topologically free modules that are closed under tensor products, in particular
on the formal representations of a complex linear algebraic group.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Canon.DrinfeldCategory.Associator
import Canon.DrinfeldCategory.Linear
import Canon.DrinfeldCategory.Braiding
import Canon.DrinfeldCategory.Monoidal
import Canon.Lemmas.LinearAlgebraicGroup.Representation

/-!
# Drinfeld categories and the formal representations of a linear algebraic group

For a Lie algebra `g` with a symmetric invariant tensor `t`, a Drinfeld associator `Φ` of `(g, t)`
makes the category of topologically free `g`-modules a braided monoidal category, with `Φ` as
associativity constraint and the flip composed with the action of `exp (ħ t / 2)` as braiding.
This is the Drinfeld category of `(g, t, Φ)`.  A full subcategory that contains the unit and is
closed under tensor products inherits the structure, and its inclusion is braided monoidal; for the
modules that come from a group this is the Drinfeld category of the group.

The main example of a smaller one comes from a subgroup `G` of `GL n ℂ` with Lie algebra `𝔤`:
the formal representations of `G` are the modules `V⟦ħ⟧` of its rational representations `V` of
finite dimension.  When `G` is Zariski closed and connected, in practice a connected reductive
group, they form the category `Rep_ħ G`, and its Drinfeld category deforms `Rep G`.

## Main definitions

* `TopologicallyFreeLieModule.IsDrinfeldCategory P t Φ`: a braided monoidal structure on the
  topologically free modules with the property `P` is the one of the Drinfeld category.
* `LinearAlgebraicGroup.IsFormalRep G`: the topologically free modules of `𝔤` that come from
  representations of `G`, the objects of `Rep_ħ G`.
* `LinearAlgebraicGroup.IsFormalRep.linear G`: `Rep_ħ G` is linear over `ℂ⟦ħ⟧`.
-/

universe u

open CategoryTheory

open scoped Matrix.Norms.L2Operator TensorProduct

namespace TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {P : ObjectProperty (TopologicallyFreeLieModule k g)}

namespace IsDrinfeldCategory

/-- The tensor product of two topologically free modules with a property that tensor products
keep: the tensor product of the modules. -/
noncomputable def tensorObj (ht : ∀ {X Y}, P X → P Y → P (TopologicallyFreeLieModule.tensorObj X Y))
    (V W : P.FullSubcategory) : P.FullSubcategory :=
  ⟨TopologicallyFreeLieModule.tensorObj V.obj W.obj, ht V.property W.property⟩

/-- The tensor product, the unit and the constraints that a series `Φ` in `U(g)^{⊗ 3}⟦ħ⟧` puts
on the modules with a property `P` that the unit has and tensor products keep: those of
`TopologicallyFreeLieModule.drinfeldStruct`, restricted to the full subcategory, so that
`(u ⊗ v) ⊗ w` goes to `Φ · (u ⊗ (v ⊗ w))`. -/
@[instance_reducible]
noncomputable def monoidalStruct (hu : P (TopologicallyFreeLieModule.unit k g))
    (ht : ∀ {X Y}, P X → P Y → P (TopologicallyFreeLieModule.tensorObj X Y))
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    MonoidalCategoryStruct P.FullSubcategory where
  tensorObj := tensorObj ht
  whiskerLeft V _ _ f := ObjectProperty.homMk (lTensorHom V.obj f.hom)
  whiskerRight f W := ObjectProperty.homMk (rTensorHom f.hom W.obj)
  tensorUnit := ⟨TopologicallyFreeLieModule.unit k g, hu⟩
  associator U V W := P.isoMk (TopologicallyFreeLieModule.associator Φ U.obj V.obj W.obj)
  leftUnitor V := P.isoMk (lid V.obj)
  rightUnitor V := P.isoMk (rid V.obj)

/-- The braiding of a Drinfeld category on the tensor product of two modules `V`, `W`, for a
tensor `t` in `g ⊗ g`: the action of `exp (ħ t / 2)` followed by the flip of the two factors. -/
noncomputable def braidingHom [Algebra ℚ k]
    (ht : ∀ {X Y}, P X → P Y → P (TopologicallyFreeLieModule.tensorObj X Y))
    (t : g ⊗[k] g) (V W : P.FullSubcategory) : tensorObj ht V W ⟶ tensorObj ht W V :=
  ObjectProperty.homMk (braidHom k g t V.obj W.obj)

end IsDrinfeldCategory

variable (P) in
/-- A braided monoidal structure on the topologically free `g`-modules over `k⟦ħ⟧` that have the
property `P` is that of the **Drinfeld category** of the tensor `t` in `g ⊗ g` and the
associator `Φ`: `Φ` is a Drinfeld associator of `(g, t)` in the sense of
`LieAlgebra.IsDrinfeldAssociator`, which includes that `t` is symmetric and invariant and that
`Φ` is invertible, invariant and `1 + ħ² / 24 [t₁₂, t₂₃]` modulo `ħ³`; the unit `k⟦ħ⟧` with zero
action has the property and tensor products keep it; the tensor product, the unit and the
constraints are those of the category of topologically free modules, with the action of `Φ` as
associativity constraint; and the braiding on `V ⊗ W` is the flip of the two factors composed
with the action of `exp (ħ t / 2)`.

For the property that every module has, this is the category of all topologically free
`g`-modules; for `LinearAlgebraicGroup.IsFormalRep G` and a closed connected group `G` it is the
deformation of the representations of `G`.

See more: egno-tensor-categories p.285 ; bzbj-integrating-quantum-groups p.15
Convention: `k` any `ℚ`-algebra; the sources differ in the objects (EGNO all topologically free modules, BZBJ those deforming `Rep G`), so `P` names them, `⊤` or `IsFormalRep G`, with the structure restricted from all modules; `Φ` also satisfies the hexagons, needed for the braiding `flip ∘ exp (ħ t / 2)`. -/
def IsDrinfeldCategory [Algebra ℚ k] (t : g ⊗[k] g)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    [mD : MonoidalCategory P.FullSubcategory] [bD : BraidedCategory P.FullSubcategory] : Prop :=
  LieAlgebra.IsDrinfeldAssociator k g t Φ ∧
    ∃ (hu : P (TopologicallyFreeLieModule.unit k g))
      (ht : ∀ {X Y}, P X → P Y → P (TopologicallyFreeLieModule.tensorObj X Y)),
      mD.toMonoidalCategoryStruct = IsDrinfeldCategory.monoidalStruct hu ht Φ ∧
        ∀ V W : P.FullSubcategory,
          HEq (@BraidedCategory.braiding P.FullSubcategory _ mD bD V W).hom
            (IsDrinfeldCategory.braidingHom ht t V W)

end TopologicallyFreeLieModule

namespace LinearAlgebraicGroup

variable {n : Type} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

/-- The topologically free module `X` of the Lie algebra `𝔤` of the subgroup `G` of `GL n ℂ` is a
**formal representation** of `G`: it is the module `V⟦ħ⟧` of a rational representation of `G` on
a space `V` of finite dimension.  That is, the space `V` of constant terms has finite dimension,
the action of `𝔤` on `V⟦ħ⟧` is constant in `ħ`, given by endomorphisms of `V`, and these
endomorphisms are the differential of a rational representation of `G` on `V`.

The morphisms of the full subcategory `(IsFormalRep G).FullSubcategory` of the category of
topologically free modules of `𝔤` are the series in `ħ` of linear maps that commute with `𝔤`.
When `G` is closed and connected in the Zariski topology, the representation behind a formal
representation is unique and these series are the series of maps of representations, so that the
full subcategory is the category `Rep_ħ G` of representations of `G` and their formal series of
maps.

See more: bzbj-integrating-quantum-groups p.15 ; bzbj-integrating-quantum-groups p.9
Convention: over `ℂ`; stated for every subgroup of `GL n ℂ`; `Rep_ħ G` is claimed only for `G` closed and connected, as the reductive group of the source is: there a representation is its `𝔤`-module `V⟦ħ⟧` and an equivariant map is one that commutes with `𝔤`. -/
def IsFormalRep : ObjectProperty (TopologicallyFreeLieModule ℂ (lieAlgebra G)) := fun X =>
  Module.Finite ℂ X.V ∧ (∀ A, X.ρ A = PowerSeries.C (PowerSeries.constantCoeff (X.ρ A))) ∧
    ∃ R : Representation ℂ G X.V, IsRational G R ∧
      IsDifferential G R fun A => PowerSeries.constantCoeff (X.ρ A)

/-- The full subcategory of the topologically free modules of `𝔤` on the formal representations
of `G`, the category `Rep_ħ G` for closed connected `G`, is **linear over the ring** `ℂ⟦ħ⟧` of
formal power series: its morphisms, the series in `ħ` of linear maps, are added degree by degree, and a
series of scalars multiplies a morphism by the Cauchy product of series.  This is the linear
structure of the category of topologically free modules, restricted to the full subcategory.

See more: standard textbooks
Convention: morphisms commute with the Lie algebra of `G`; for closed connected `G` they are the series of maps of representations. -/
noncomputable instance IsFormalRep.linear :
    Linear (PowerSeries ℂ) (IsFormalRep G).FullSubcategory :=
  Linear.fullSubcategory (IsFormalRep G)

private theorem eq_C_constantCoeff {S : Type*} [Semiring S] {f : PowerSeries S} {a : S}
    (h : f = PowerSeries.C a) : f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  rw [h, PowerSeries.constantCoeff_C]

private theorem constantCoeff_eq {S : Type*} [Semiring S] {f : PowerSeries S} {a : S}
    (h : f = PowerSeries.C a) : PowerSeries.constantCoeff f = a := by
  rw [h, PowerSeries.constantCoeff_C]

theorem isFormalRep_unit :
    IsFormalRep G (TopologicallyFreeLieModule.unit ℂ (lieAlgebra G)) := by
  have hρ : ∀ A : lieAlgebra G, (TopologicallyFreeLieModule.unit ℂ (lieAlgebra G)).ρ A =
      PowerSeries.C 0 := fun A => by
    rw [map_zero]
    exact TopologicallyFreeLieModule.unit_ρ_apply A
  have h : (fun A : lieAlgebra G => PowerSeries.constantCoeff
      ((TopologicallyFreeLieModule.unit ℂ (lieAlgebra G)).ρ A)) = fun _ => 0 :=
    funext fun A => constantCoeff_eq (hρ A)
  refine ⟨Module.Finite.self ℂ, fun A => eq_C_constantCoeff (hρ A), ?_⟩
  refine ⟨Representation.trivial ℂ G ℂ, isRational_trivial G, ?_⟩
  rw [h]
  exact isDifferential_trivial G

theorem isFormalRep_tensorObj {X Y : TopologicallyFreeLieModule ℂ (lieAlgebra G)}
    (hX : IsFormalRep G X) (hY : IsFormalRep G Y) :
    IsFormalRep G (TopologicallyFreeLieModule.tensorObj X Y) := by
  obtain ⟨finX, cX, R, hR, dR⟩ := hX
  obtain ⟨finY, cY, S, hS, dS⟩ := hY
  have hρ : ∀ A, (TopologicallyFreeLieModule.tensorObj X Y).ρ A =
      PowerSeries.C (Module.End.rTensorAlgHom ℂ X.V Y.V (PowerSeries.constantCoeff (X.ρ A)) +
        Module.End.lTensorAlgHom ℂ Y.V X.V (PowerSeries.constantCoeff (Y.ρ A))) := by
    intro A
    have e := TopologicallyFreeLieModule.tensorObj_ρ_apply X Y A
    rw [cX A, cY A, PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply, PowerSeries.map_C,
      PowerSeries.map_C, ← map_add] at e
    exact e
  have h : (fun A : lieAlgebra G => PowerSeries.constantCoeff
      ((TopologicallyFreeLieModule.tensorObj X Y).ρ A)) = fun A =>
        Module.End.rTensorAlgHom ℂ X.V Y.V (PowerSeries.constantCoeff (X.ρ A)) +
          Module.End.lTensorAlgHom ℂ Y.V X.V (PowerSeries.constantCoeff (Y.ρ A)) :=
    funext fun A => constantCoeff_eq (hρ A)
  refine ⟨?_, fun A => eq_C_constantCoeff (hρ A), R.tprod S, isRational_tprod G hR hS, ?_⟩
  · change Module.Finite ℂ (X.V ⊗[ℂ] Y.V)
    infer_instance
  · rw [h]
    exact isDifferential_tprod G dR dS

end LinearAlgebraicGroup
