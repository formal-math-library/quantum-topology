import Canon.AlgebraicTopology.ModelCategory.TopCat.Cofibration
import Mathlib.Algebra.Group.Action.Option

open CategoryTheory Limits MonoidalCategory TopCat unitInterval

namespace WideningHCofibration

/-- The infinite cyclic group, written multiplicatively. -/
abbrev Z := Multiplicative ℤ

/-- The underlying set of `Z`, as a space with the discrete topology, `Z` acting by left
translation: the free orbit. -/
def ZOrbit := Z

/-- The orbit carries the discrete topology. -/
instance : TopologicalSpace ZOrbit := ⊥

/-- The topology of the orbit is discrete. -/
instance : DiscreteTopology ZOrbit := ⟨rfl⟩

/-- `Z` acts on its orbit by left translation. -/
instance : MulAction Z ZOrbit := inferInstanceAs (MulAction Z Z)

/-- The dropped assumption fails: `Z` with the discrete topology is not compact. -/
theorem not_compactSpace_ZOrbit : ¬ CompactSpace ZOrbit := fun _ =>
  haveI : Finite ZOrbit := finite_of_compact_of_discrete
  haveI : Finite ℤ := Finite.of_equiv ZOrbit Multiplicative.toAdd
  not_finite ℤ

/-- `T ⊔ {x}` (`none` is the added point `x`), with the discrete topology. -/
def AddPt (T : Type) := Option T

/-- `T ⊔ {x}` carries the discrete topology. -/
instance (T : Type) : TopologicalSpace (AddPt T) := ⊥

/-- The topology of `T ⊔ {x}` is discrete. -/
instance (T : Type) : DiscreteTopology (AddPt T) := ⟨rfl⟩

/-- `Z` acts on `T ⊔ {x}` as on `T`, fixing `x`. -/
instance (T : Type) [MulAction Z T] : MulAction Z (AddPt T) :=
  inferInstanceAs (MulAction Z (Option T))

/-- A discrete space with a `Z`-action, as a `Z`-space. -/
def ofDiscrete (T : Type) [TopologicalSpace T] [DiscreteTopology T] [MulAction Z T] :
    Action TopCat.{0} Z where
  V := TopCat.of T
  ρ :=
    { toFun g := TopCat.ofHom ⟨fun t : T => g • t, continuous_of_discreteTopology⟩
      map_one' := TopCat.ext fun t => one_smul Z t
      map_mul' g h := TopCat.ext fun t => mul_smul g h t }

/-- The inclusion `T ⟶ T ⊔ {x}`, the added point fixed by `Z`. -/
def incl (T : Type) [TopologicalSpace T] [DiscreteTopology T] [MulAction Z T] :
    ofDiscrete T ⟶ ofDiscrete (AddPt T) where
  hom := TopCat.ofHom ⟨fun t : T => (some t : Option T), continuous_of_discreteTopology⟩
  comm _ := TopCat.ext fun _ => rfl

/-- For a discrete `Z`-space `T`, the inclusion `T ⟶ T ⊔ {x}` is a `Z`-cofibration: the
extension is `H` on `T × I` and constant at `φ(x)` on `{x} × I`; `φ(x)` is fixed by `Z`
because `x` is and `φ` is equivariant. -/
theorem isHCofibration_incl (T : Type) [TopologicalSpace T] [DiscreteTopology T]
    [MulAction Z T] : Action.IsHCofibration (incl T) := by
  intro Y φ H hH h0
  let F : AddPt T × I → Y.V := fun q =>
    Option.elim (q.1 : Option T) (φ.hom.hom (none : Option T)) fun a => H (a, q.2)
  have hF : Continuous F := continuous_prod_of_discrete_left.2 fun p => by
    change Option T at p
    cases p with
    | none => exact continuous_const
    | some a => exact H.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨F, hF⟩, fun g x t => ?_, fun x => ?_, fun a t => rfl⟩
  · change Option T at x
    cases x with
    | none => exact ConcreteCategory.congr_hom (φ.comm g) (none : Option T)
    | some a => exact hH g a t
  · change Option T at x
    cases x with
    | none => rfl
    | some a => exact h0 a

/-- Fact (1), not degenerate: at the group `Z`, the inclusion of the free orbit `Z` into
`Z ⊔ {x}` is a `Z`-cofibration. -/
theorem isHCofibration_orbit : Action.IsHCofibration (incl ZOrbit) :=
  isHCofibration_incl ZOrbit

/-- Fact (2) beside fact (1): the group at which the orbit inclusion is a `Z`-cofibration is not
compact in its discrete topology. -/
theorem isHCofibration_orbit_and_not_compactSpace :
    Action.IsHCofibration (incl ZOrbit) ∧ ¬ CompactSpace ZOrbit :=
  ⟨isHCofibration_orbit, not_compactSpace_ZOrbit⟩

/-- `Z₊ = {∗} ⊔ Z`, based at `∗`. -/
def plusBased : Under (𝟙_ (Action TopCat.{0} Z)) :=
  Under.mk (Y := ofDiscrete (AddPt ZOrbit))
    { hom := TopCat.ofHom (ContinuousMap.const _ (none : Option ZOrbit))
      comm := fun _ => TopCat.ext fun _ => rfl }

/-- `Z₊ ⊔ {x}`, based at `∗`. -/
def plusPtBased : Under (𝟙_ (Action TopCat.{0} Z)) :=
  Under.mk (Y := ofDiscrete (AddPt (AddPt ZOrbit)))
    { hom := TopCat.ofHom (ContinuousMap.const _ (some none : Option (AddPt ZOrbit)))
      comm := fun _ => TopCat.ext fun _ => rfl }

/-- The based inclusion `Z₊ ⟶ Z₊ ⊔ {x}`. -/
def plusIncl : plusBased ⟶ plusPtBased :=
  Under.homMk (incl (AddPt ZOrbit)) (Action.Hom.ext (TopCat.ext fun _ => rfl))

/-- Fact (1), based clause, not degenerate: at the group `Z`, the based inclusion
`Z₊ ⟶ Z₊ ⊔ {x}` is a based `Z`-cofibration (its underlying map is a `Z`-cofibration). -/
theorem isBasedHCofibration_plusIncl : Action.IsBasedHCofibration plusIncl :=
  fun Y φ H hH _ h0 => isHCofibration_incl (AddPt ZOrbit) Y.right φ.right H hH h0

/-- Fact (2) beside fact (1), based clause: the group is not compact in its discrete topology. -/
theorem isBasedHCofibration_plusIncl_and_not_compactSpace :
    Action.IsBasedHCofibration plusIncl ∧ ¬ CompactSpace ZOrbit :=
  ⟨isBasedHCofibration_plusIncl, not_compactSpace_ZOrbit⟩

end WideningHCofibration
