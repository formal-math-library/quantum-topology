/-
Modules over a group nerve twisted by a comodule algebra.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.GroupHopf
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Twisting a module over a group nerve by a comodule algebra

Let `U` be the nerve of a group over a ring `k`, `A` an algebra with a coaction of `U(2)` and `M`
a module over the nerve. At a nonempty finite set `T` we have `A ⊗ M(T)`, and every edge of `T`
twists it. The twisted module at `S` is the part of `A ⊗ M(S + 1)` on which the two ways of
adding a second point agree up to the twist; at each point of `S` it is `A ⊗ M(S)`, and it is
linear over the invariants of `A`.

An equivariant unital linear map from `U(2)` to `A`, a total integral, retracts the untwisted
functor `S ↦ A ⊗ M(S + 1)` onto the twisted one, when `M` is cartesian.
-/

open CategoryTheory Limits TensorProduct

universe u

namespace DerivedGeometry.SupportConditions.GroupNerve

open FintypeCat

attribute [local instance 100] vertexAlgebra

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

/-- The value of a module at a finite set. -/
abbrev value (M : NerveModule U) (T : FintypeCat.{0}) : Type u :=
  ((NerveModule.eval U T).obj M : Type u)

/-- The values at nonempty sets as modules over the objects. -/
@[instance_reducible]
noncomputable def valueModule (M : NerveModule U)
    (T : FintypeCat.{0}) [Nonempty T] : Module (U.obj point) (value M T) :=
  Module.compHom _ (algebraMap (U.obj point) (U.obj T))

attribute [local instance 100] valueModule

/-- The values at nonempty sets form towers. -/
theorem valueTower (M : NerveModule U) (T : FintypeCat.{0})
    [Nonempty T] : IsScalarTower (U.obj point) (U.obj T) (value M T) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

attribute [local instance 100] valueTower

/-- The transition map, additively. -/
noncomputable def restrictMap (M : NerveModule U) {S T : FintypeCat.{0}} (f : S ⟶ T) :
    value M S →+ value M T :=
  (((NerveModule.underlying U).obj M).map f).hom

/-- Transition maps are semilinear. -/
theorem restrictMap_smul (M : NerveModule U) {S T : FintypeCat.{0}} (f : S ⟶ T) (u : U.obj S)
    (m : value M S) : restrictMap M f (u • m) = (U.map f).hom u • restrictMap M f m :=
  ((NerveModule.restriction U f).app M).hom.map_smul u m

/-- Transition maps compose. -/
theorem restrictMap_comp (M : NerveModule U) {R S T : FintypeCat.{0}} (f : R ⟶ S) (g : S ⟶ T)
    (m : value M R) : restrictMap M g (restrictMap M f m) = restrictMap M (f ≫ g) m :=
  (congrArg (fun φ ↦ φ.hom m) (((NerveModule.underlying U).obj M).map_comp f g)).symm

/-- The identity transition map. -/
theorem restrictMap_id (M : NerveModule U) {S : FintypeCat.{0}} (m : value M S) :
    restrictMap M (𝟙 S) m = m :=
  congrArg (fun φ ↦ φ.hom m) (((NerveModule.underlying U).obj M).map_id S)

variable (hst : U.map (vertex (0 : two)) = U.map (vertex (1 : two))) (M : NerveModule U)

/-- The transition map between nonempty sets, linearly. -/
noncomputable def valueMap {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (f : S ⟶ T) :
    value M S →ₗ[U.obj point] value M T :=
  { restrictMap M f with
    map_smul' := fun a m ↦ by
      change restrictMap M f (algebraMap (U.obj point) (U.obj S) a • m) =
        algebraMap (U.obj point) (U.obj T) a • restrictMap M f m
      rw [restrictMap_smul, ← (mapHom hst f).commutes a]
      rfl }

/-- The transition map between nonempty sets on elements. -/
theorem valueMap_apply {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (f : S ⟶ T)
    (m : value M S) : valueMap hst M f m = restrictMap M f m :=
  rfl

variable {A : Type u} [CommRing A] [Algebra (U.obj point) A]

variable (A) in
/-- The transition map of `A ⊗ M`. -/
noncomputable def fibreMap {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (f : S ⟶ T) :
    A ⊗[U.obj point] value M S →ₗ[A] A ⊗[U.obj point] value M T :=
  (valueMap hst M f).baseChange A

/-- The transition map on a pure tensor. -/
@[simp]
theorem fibreMap_tmul {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (f : S ⟶ T) (a : A)
    (m : value M S) : fibreMap hst M A f (a ⊗ₜ m) = a ⊗ₜ restrictMap M f m :=
  rfl

/-- Transition maps of `A ⊗ M` compose. -/
theorem fibreMap_comp {R S T : FintypeCat.{0}} [Nonempty R] [Nonempty S] [Nonempty T] (f : R ⟶ S)
    (g : S ⟶ T) (z : A ⊗[U.obj point] value M R) :
    fibreMap hst M A g (fibreMap hst M A f z) = fibreMap hst M A (f ≫ g) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [restrictMap_comp]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The identity transition map of `A ⊗ M`. -/
theorem fibreMap_id {S : FintypeCat.{0}} [Nonempty S] (z : A ⊗[U.obj point] value M S) :
    fibreMap hst M A (𝟙 S) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [restrictMap_id]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Composites of transition maps agree when the maps of sets do. -/
theorem fibreMap_congr {R S S' T : FintypeCat.{0}} [Nonempty R] [Nonempty S] [Nonempty S']
    [Nonempty T] {f : R ⟶ S} {g : S ⟶ T} {f' : R ⟶ S'} {g' : S' ⟶ T} (h : f ≫ g = f' ≫ g')
    (z : A ⊗[U.obj point] value M R) :
    fibreMap hst M A g (fibreMap hst M A f z) = fibreMap hst M A g' (fibreMap hst M A f' z) := by
  rw [fibreMap_comp, fibreMap_comp, h]

/-- A coaction of the functions on the group on an algebra. -/
structure IsCoaction (hU : IsGroupoidNerve U)
    (ρ : A →ₐ[U.obj point] A ⊗[U.obj point] U.obj two) : Prop where
  /-- Coassociativity. -/
  assoc : (Algebra.TensorProduct.assoc (U.obj point) (U.obj point) (U.obj point) A (U.obj two)
      (U.obj two)).toAlgHom.comp
      ((Algebra.TensorProduct.map ρ (AlgHom.id (U.obj point) (U.obj two))).comp ρ) =
    (Algebra.TensorProduct.map (AlgHom.id (U.obj point) A) (comulHom hst hU)).comp ρ
  /-- The unit acts trivially. -/
  counit : (Algebra.TensorProduct.rid (U.obj point) (U.obj point) A).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id (U.obj point) A) (unitHom hst)).comp ρ) =
    AlgHom.id (U.obj point) A

variable (ρ : A →ₐ[U.obj point] A ⊗[U.obj point] U.obj two)

/-- The coaction read on an edge. -/
noncomputable def edgeCoact {T : FintypeCat.{0}} [Nonempty T] (x y : T) :
    A →ₐ[U.obj point] A ⊗[U.obj point] U.obj T :=
  (Algebra.TensorProduct.map (AlgHom.id (U.obj point) A) (edgeHom hst x y)).comp ρ

/-- The action of `A ⊗ U(T)` on an element of `M(T)`. -/
noncomputable def actOn {T : FintypeCat.{0}} [Nonempty T] (m : value M T) :
    A ⊗[U.obj point] U.obj T →ₗ[A] A ⊗[U.obj point] value M T :=
  ((LinearMap.toSpanSingleton (U.obj T) (value M T) m).restrictScalars (U.obj point)).baseChange A

omit hst ρ in
/-- The action on a pure tensor. -/
@[simp]
theorem actOn_tmul {T : FintypeCat.{0}} [Nonempty T] (m : value M T) (a : A) (u : U.obj T) :
    actOn M m (a ⊗ₜ u) = a ⊗ₜ (u • m) :=
  rfl

omit hst ρ in
/-- Acting on a multiple. -/
theorem actOn_smul {T : FintypeCat.{0}} [Nonempty T] (u : U.obj T) (m : value M T)
    (z : A ⊗[U.obj point] U.obj T) : actOn M (u • m) z = actOn M m (z * (1 ⊗ₜ u)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [smul_smul]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]

omit hst ρ in
/-- Acting on a sum. -/
theorem actOn_add {T : FintypeCat.{0}} [Nonempty T] (m n : value M T)
    (z : A ⊗[U.obj point] U.obj T) : actOn M (m + n) z = actOn M m z + actOn M n z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [smul_add, tmul_add]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

/-- The twist of `A ⊗ M(T)` along an edge. -/
noncomputable def twist {T : FintypeCat.{0}} [Nonempty T] (x y : T) :
    A ⊗[U.obj point] value M T →ₗ[U.obj point] A ⊗[U.obj point] value M T :=
  TensorProduct.lift (LinearMap.mk₂ (U.obj point) (fun a m ↦ actOn M m (edgeCoact hst ρ x y a))
    (fun a b m ↦ by simp only [map_add])
    (fun c a m ↦ by rw [map_smul, LinearMap.map_smul_of_tower])
    (fun a m n ↦ by
      induction edgeCoact hst ρ x y a using TensorProduct.induction_on with
      | zero => simp
      | tmul b v => simp [tmul_add]
      | add p q hp hq => simp only [map_add, hp, hq]; abel)
    (fun c a m ↦ by
      induction edgeCoact hst ρ x y a using TensorProduct.induction_on with
      | zero => simp
      | tmul b v => rw [actOn_tmul, actOn_tmul, smul_comm, tmul_smul]
      | add p q hp hq => simp only [map_add, hp, hq, smul_add]))

/-- The twist on a pure tensor. -/
theorem twist_tmul {T : FintypeCat.{0}} [Nonempty T] (x y : T) (a : A) (m : value M T) :
    twist hst M ρ x y (a ⊗ₜ m) = actOn M m (edgeCoact hst ρ x y a) :=
  rfl

/-- Invariants pass through the twist. -/
theorem twist_smul {T : FintypeCat.{0}} [Nonempty T] (x y : T) {r : A} (hr : ρ r = r ⊗ₜ 1)
    (z : A ⊗[U.obj point] value M T) : twist hst M ρ x y (r • z) = r • twist hst M ρ x y z := by
  have h : edgeCoact hst ρ x y r = r ⊗ₜ 1 := by simp [edgeCoact, hr]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [TensorProduct.smul_tmul', twist_tmul, twist_tmul, smul_eq_mul, map_mul, h,
      ← map_smul (actOn M m)]
    congr 1
    induction edgeCoact hst ρ x y a using TensorProduct.induction_on with
    | zero => simp
    | tmul b v => simp [TensorProduct.smul_tmul']
    | add p q hp hq => simp only [mul_add, smul_add, hp, hq]
  | add p q hp hq => simp only [smul_add, map_add, hp, hq]

/-- Twists are natural in the set. -/
theorem twist_fibreMap {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (f : S ⟶ T) (x y : S)
    (z : A ⊗[U.obj point] value M S) :
    twist hst M ρ (f x) (f y) (fibreMap hst M A f z) =
      fibreMap hst M A f (twist hst M ρ x y z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [fibreMap_tmul, twist_tmul, twist_tmul]
    simp only [edgeCoact, AlgHom.comp_apply]
    rw [← mapHom_edgeHom hst f x y]
    induction ρ a using TensorProduct.induction_on with
    | zero => simp
    | tmul b v => simp [restrictMap_smul, mapHom_apply]
    | add p q hp hq => simp only [map_add, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

variable {hst ρ} {hU : IsGroupoidNerve U} (hρ : IsCoaction hst hU ρ)

include hρ in
/-- A loop does not twist. -/
theorem twist_self {T : FintypeCat.{0}} [Nonempty T] (x : T)
    (z : A ⊗[U.obj point] value M T) : twist hst M ρ x x z = z := by
  have h : ∀ a, edgeCoact hst ρ x x a = a ⊗ₜ 1 := by
    intro a
    have h₁ := AlgHom.congr_fun hρ.counit a
    rw [AlgHom.id_apply] at h₁
    conv_rhs => rw [← h₁]
    simp only [edgeCoact, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    induction ρ a using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
      simp [edgeHom_self, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [twist_tmul, h]
  | add p q hp hq => simp only [map_add, hp, hq]

include hρ in
/-- Twists along consecutive edges compose. -/
theorem twist_twist {T : FintypeCat.{0}} [Nonempty T] (x y z : T)
    (w : A ⊗[U.obj point] value M T) :
    twist hst M ρ x y (twist hst M ρ y z w) = twist hst M ρ x z w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [twist_tmul, twist_tmul]
    have h₁ : ∀ v : A ⊗[U.obj point] U.obj two,
        twist hst M ρ x y (actOn M m (Algebra.TensorProduct.map (AlgHom.id (U.obj point) A)
          (edgeHom hst y z) v)) =
        actOn M m (Algebra.TensorProduct.map (AlgHom.id (U.obj point) A) (path hst x y z)
          ((Algebra.TensorProduct.assoc (U.obj point) (U.obj point) (U.obj point) A (U.obj two)
            (U.obj two)) (Algebra.TensorProduct.map ρ (AlgHom.id (U.obj point) (U.obj two)) v))) := by
      intro v
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul b h =>
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, actOn_tmul, twist_tmul, actOn_smul,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, edgeCoact, AlgHom.comp_apply]
        congr 1
        induction ρ b using TensorProduct.induction_on with
        | zero => simp
        | tmul c g => simp [path]
        | add p q hp hq => simp only [map_add, add_mul, add_tmul, hp, hq]
      | add p q hp hq => simp only [map_add, hp, hq]
    have h₂ : ∀ v : A ⊗[U.obj point] U.obj two,
        Algebra.TensorProduct.map (AlgHom.id (U.obj point) A) (path hst x y z)
          (Algebra.TensorProduct.map (AlgHom.id (U.obj point) A) (comulHom hst hU) v) =
        Algebra.TensorProduct.map (AlgHom.id (U.obj point) A) (edgeHom hst x z) v := by
      intro v
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul b h => simp [← path_comulHom hst hU x y z]
      | add p q hp hq => simp only [map_add, hp, hq]
    exact (h₁ (ρ a)).trans (congrArg (actOn M m) ((congrArg _ (AlgHom.congr_fun hρ.assoc a)).trans
      (h₂ (ρ a))))
  | add p q hp hq => simp only [map_add, hp, hq]

/-! ### The twisted module -/

/-- The two new points of two point additions. -/
abbrev ptOld (S : FintypeCat.{0}) : (appendRight point).obj ((appendRight point).obj S) :=
  old (pt S)

/-- Skip the first of two added points. -/
abbrev skipFirst (S : FintypeCat.{0}) :
    (appendRight point).obj S ⟶ (appendRight point).obj ((appendRight point).obj S) :=
  (appendRight point).map (inlHom S point)

/-- Collapse a point onto an old one. -/
def collapse {S : FintypeCat.{0}} (s : S) : (appendRight point).obj S ⟶ S :=
  homMk (Sum.elim id fun _ ↦ s)

variable (hst ρ) in
/-- The invariants. -/
noncomputable def invariants : Subalgebra (U.obj point) A :=
  AlgHom.equalizer ρ Algebra.TensorProduct.includeLeft

variable (hst ρ) in
/-- The twisted module at a finite set. -/
noncomputable def twisted (S : FintypeCat.{0}) : Submodule (invariants ρ)
    (A ⊗[U.obj point] value M ((appendRight point).obj S)) where
  carrier := {w | fibreMap hst M A (inlHom ((appendRight point).obj S) point) w =
    twist hst M ρ (ptOld S) (pt ((appendRight point).obj S)) (fibreMap hst M A (skipFirst S) w)}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    simp only [Set.mem_ofPred_eq, map_add] at hv hw ⊢
    rw [hv, hw]
  smul_mem' r w hw := by
    simp only [Set.mem_ofPred_eq] at hw ⊢
    change fibreMap hst M A _ ((r : A) • w) = twist hst M ρ _ _ (fibreMap hst M A _ ((r : A) • w))
    rw [map_smul, map_smul, twist_smul hst M ρ _ _ r.2, hw]

/-- Membership in the twisted module. -/
theorem mem_twisted {S : FintypeCat.{0}}
    {w : A ⊗[U.obj point] value M ((appendRight point).obj S)} :
    w ∈ twisted hst M ρ S ↔ fibreMap hst M A (inlHom ((appendRight point).obj S) point) w =
      twist hst M ρ (ptOld S) (pt ((appendRight point).obj S))
        (fibreMap hst M A (skipFirst S) w) :=
  Iff.rfl

/-- Transition maps preserve the twisted module. -/
theorem fibreMap_mem_twisted {S T : FintypeCat.{0}} (f : S ⟶ T)
    {w : A ⊗[U.obj point] value M ((appendRight point).obj S)} (hw : w ∈ twisted hst M ρ S) :
    fibreMap hst M A ((appendRight point).map f) w ∈ twisted hst M ρ T := by
  rw [mem_twisted] at hw ⊢
  rw [fibreMap_congr hst M (f' := inlHom ((appendRight point).obj S) point)
    (g' := (appendRight point).map ((appendRight point).map f)) (by ext (x | x) <;> rfl), hw,
    fibreMap_congr hst M (f := (appendRight point).map f) (g := skipFirst T) (f' := skipFirst S)
      (g' := (appendRight point).map ((appendRight point).map f)) (by ext (x | x) <;> rfl)]
  exact (twist_fibreMap hst M ρ ((appendRight point).map ((appendRight point).map f)) _ _ _).symm

variable (hst ρ) in
/-- The untwisted functor `S ↦ A ⊗ M(S + 1)`, linear over the invariants. -/
noncomputable def coinduced : FintypeCat.{0} ⥤ ModuleCat.{u} (invariants ρ) where
  obj S := ModuleCat.of _ (A ⊗[U.obj point] value M ((appendRight point).obj S))
  map f := ModuleCat.ofHom
    ((fibreMap hst M A ((appendRight point).map f)).restrictScalars (invariants ρ))
  map_id S := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    change fibreMap hst M A _ z = z
    rw [(appendRight point).map_id, fibreMap_id]
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    change fibreMap hst M A _ z = fibreMap hst M A _ (fibreMap hst M A _ z)
    rw [fibreMap_comp, ← (appendRight point).map_comp]

variable (hst ρ) in
/-- The twisted module as a functor. -/
noncomputable def twistedFunctor : FintypeCat.{0} ⥤ ModuleCat.{u} (invariants ρ) where
  obj S := ModuleCat.of _ (twisted hst M ρ S)
  map f := ModuleCat.ofHom
    (((coinduced hst M ρ).map f).hom.restrict fun _ hw ↦ fibreMap_mem_twisted M f hw)
  map_id S := by
    ext w
    exact congrArg (fun φ ↦ φ.hom w.1) ((coinduced hst M ρ).map_id S)
  map_comp f g := by
    ext w
    exact congrArg (fun φ ↦ φ.hom w.1) ((coinduced hst M ρ).map_comp f g)

variable (hst ρ) in
/-- The inclusion of the twisted module. -/
noncomputable def twistedInclusion : twistedFunctor hst M ρ ⟶ coinduced hst M ρ where
  app S := ModuleCat.ofHom (twisted hst M ρ S).subtype

include hρ in
/-- At a point of the set the twisted module is `A ⊗ M(S)`. -/
theorem exists_equiv_twisted {S : FintypeCat.{0}} [Nonempty S] (s : S) :
    ∃ e : twisted hst M ρ S ≃ₗ[invariants ρ] A ⊗[U.obj point] value M S,
      ∀ w, e w = fibreMap hst M A (collapse s) w.1 := by
  let i : S ⟶ (appendRight point).obj S := inlHom S point
  have hmem : ∀ v : A ⊗[U.obj point] value M S,
      twist hst M ρ (pt S) (old s) (fibreMap hst M A i v) ∈ twisted hst M ρ S := fun v ↦ by
    rw [mem_twisted, ← twist_fibreMap, ← twist_fibreMap,
      fibreMap_congr hst M (f := i) (g := skipFirst S) (f' := i)
        (g' := inlHom ((appendRight point).obj S) point) rfl]
    exact (twist_twist M hρ _ _ _ _).symm
  have hleft : ∀ w : twisted hst M ρ S,
      twist hst M ρ (pt S) (old s) (fibreMap hst M A i (fibreMap hst M A (collapse s) w.1)) =
        w.1 := fun w ↦ by
    let g : (appendRight point).obj ((appendRight point).obj S) ⟶ (appendRight point).obj S :=
      homMk (Sum.elim id fun _ ↦ old s)
    have h := congrArg (fibreMap hst M A g) ((mem_twisted M).1 w.2)
    rw [fibreMap_comp, show inlHom ((appendRight point).obj S) point ≫ g = 𝟙 _ from rfl,
      fibreMap_id, ← twist_fibreMap, fibreMap_congr hst M (f := skipFirst S) (g := g)
        (f' := collapse s) (g' := i) (by ext (x | x) <;> rfl)] at h
    exact h.symm
  have hright : ∀ v : A ⊗[U.obj point] value M S,
      fibreMap hst M A (collapse s) (twist hst M ρ (pt S) (old s) (fibreMap hst M A i v)) = v :=
    fun v ↦ by
    rw [← twist_fibreMap, fibreMap_comp, show i ≫ collapse s = 𝟙 S from rfl, fibreMap_id]
    exact twist_self M hρ _ _
  exact ⟨
    { toLinearMap := ((fibreMap hst M A (collapse s)).restrictScalars (invariants ρ)).comp
        (twisted hst M ρ S).subtype
      invFun := fun v ↦ ⟨_, hmem v⟩
      left_inv := fun w ↦ Subtype.ext (hleft w)
      right_inv := hright }, fun _ ↦ rfl⟩

/-! ### The retraction -/

section Retraction

variable (hst) in
/-- The map `M(T) ⊗ U(2) → M(T + 1)` reading functions on the edge from the new point. -/
noncomputable def glueValue (T : FintypeCat.{0}) [Nonempty T] (t : T) :
    value M T ⊗[U.obj point] U.obj two →ₗ[U.obj point] value M ((appendRight point).obj T) :=
  TensorProduct.lift (LinearMap.mk₂ (U.obj point)
    (fun m h ↦ edgeHom hst (pt T) (old t) h • valueMap hst M (inlHom T point) m)
    (fun m n h ↦ by rw [map_add, smul_add])
    (fun c m h ↦ by rw [map_smul, smul_comm])
    (fun m h g ↦ by rw [map_add, add_smul])
    (fun c m h ↦ by rw [map_smul, smul_assoc]))

/-- The gluing map on a pure tensor. -/
@[simp]
theorem glueValue_tmul (T : FintypeCat.{0}) [Nonempty T] (t : T) (m : value M T) (h : U.obj two) :
    glueValue hst M T t (m ⊗ₜ h) =
      edgeHom hst (pt T) (old t) h • restrictMap M (inlHom T point) m :=
  rfl

omit hst in
/-- A module map that becomes invertible after extension of scalars is a base change. -/
theorem bijective_lift_smul {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] {f : R →+* R'}
    (hf : algebraMap R R' = f) {X : ModuleCat.{u} R} {Y : ModuleCat.{u} R'}
    (φ : X ⟶ (ModuleCat.restrictScalars f).obj Y)
    (hφ : IsIso (((ModuleCat.extendRestrictScalarsAdj f).homEquiv X Y).symm φ))
    (θ : R' ⊗[R] X →+ Y) (hθ : ∀ (u : R') (x : X), θ (u ⊗ₜ x) = u • (φ.hom x : Y)) :
    Function.Bijective θ := by
  obtain rfl : ‹Algebra R R'› = f.toAlgebra := Algebra.algebra_ext _ _ fun r ↦ by
    exact RingHom.congr_fun hf r
  have h : ⇑θ = ⇑(((ModuleCat.extendRestrictScalarsAdj f).homEquiv X Y).symm φ).hom := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero θ).trans (map_zero _).symm
    | tmul u x => exact (hθ u x).trans rfl
    | add p q hp hq => exact (map_add θ p q).trans (((congrArg₂ (· + ·) hp hq)).trans (map_add _ p q).symm)
  rw [h]
  exact ConcreteCategory.bijective_of_isIso _

variable (hM : NerveModule.IsCartesian M)

include hM hU in
/-- For a cartesian module, adding a point glues one copy of `U(2)`. -/
theorem bijective_glueValue (T : FintypeCat.{0}) [Nonempty T] (t : T) :
    Function.Bijective (glueValue hst M T t) := by
  let V := value M point
  let ext : ∀ (S : FintypeCat.{0}) [Nonempty S] (s : S), U.obj S ⊗[U.obj point] V →+ value M S :=
    fun S _ s ↦ TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun u ↦ (DistribSMul.toAddMonoidHom (value M S) u).comp
          (restrictMap M (vertex s)))
        fun u v ↦ by ext x; exact add_smul u v _)
      fun c u x ↦ by
        change (c • u) • restrictMap M (vertex s) x = u • restrictMap M (vertex s) (c • x)
        rw [restrictMap_smul, ← algebraMap_eq hst s, Algebra.smul_def, mul_comm, mul_smul]
  have hext : ∀ (S : FintypeCat.{0}) [Nonempty S] (s : S), Function.Bijective (ext S s) :=
    fun S _ s ↦ bijective_lift_smul (algebraMap_eq hst s) ((NerveModule.restriction U (vertex s)).app M)
      (hM S s) _ fun _ _ ↦ rfl
  let Γ := Algebra.TensorProduct.productMap (mapHom hst (inlHom T point))
    (edgeHom hst (pt T) (old t))
  have hΓ : Function.Bijective Γ := bijective_glue_in hst hU T t
  have key : ∀ (z : U.obj T ⊗[U.obj point] V) (h : U.obj two),
      glueValue hst M T t (ext T t z ⊗ₜ h) = ext _ (old t) ((LinearEquiv.rTensor V
        (AlgEquiv.ofBijective Γ hΓ).toLinearEquiv)
          ((TensorProduct.assoc (U.obj point) (U.obj T) (U.obj two) V).symm
            ((TensorProduct.comm (U.obj point) V (U.obj two)).toLinearMap.lTensor (U.obj T)
              ((TensorProduct.assoc (U.obj point) (U.obj T) V (U.obj two)) (z ⊗ₜ h))))) := by
    intro z h
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u x =>
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, LinearEquiv.rTensor_tmul,
        glueValue_tmul, AlgEquiv.toLinearEquiv_apply, AlgEquiv.ofBijective_apply]
      change edgeHom hst (pt T) (old t) h •
          restrictMap M (inlHom T point) (u • restrictMap M (vertex t) x) =
        Γ (u ⊗ₜ h) • restrictMap M (vertex (old t)) x
      rw [restrictMap_smul, restrictMap_comp, smul_smul,
        show vertex t ≫ inlHom T point = vertex (old t) from by ext; rfl,
        Algebra.TensorProduct.productMap_apply_tmul, mul_comm]
      rfl
    | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
  let eT : (U.obj T ⊗[U.obj point] V) ≃ₗ[U.obj point] value M T := LinearEquiv.ofBijective
    { ext T t with
      map_smul' := fun c z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u x =>
          change (c • u) • restrictMap M (vertex t) x = c • u • restrictMap M (vertex t) x
          exact smul_assoc c u _
        | add p q hp hq => simp_all [smul_add] } (hext T t)
  have hall : ∀ z : (U.obj T ⊗[U.obj point] V) ⊗[U.obj point] U.obj two,
      glueValue hst M T t (eT.rTensor (U.obj two) z) = ext _ (old t) ((LinearEquiv.rTensor V
        (AlgEquiv.ofBijective Γ hΓ).toLinearEquiv)
          ((TensorProduct.assoc (U.obj point) (U.obj T) (U.obj two) V).symm
            ((TensorProduct.comm (U.obj point) V (U.obj two)).lTensor (U.obj T)
              ((TensorProduct.assoc (U.obj point) (U.obj T) V (U.obj two)) z)))) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul w h => exact key w h
    | add p q hp hq => simp only [map_add, hp, hq]
  rw [← Function.Bijective.of_comp_iff _ (eT.rTensor (U.obj two)).bijective,
    show glueValue hst M T t ∘ eT.rTensor (U.obj two) = _ from funext hall]
  exact (hext _ (old t)).comp ((LinearEquiv.bijective _).comp ((LinearEquiv.bijective _).comp
    ((LinearEquiv.bijective _).comp (LinearEquiv.bijective _))))

variable (φ : U.obj two →ₗ[U.obj point] A)

/-- Evaluation of the last factor by `φ`. -/
noncomputable def integrate (T : FintypeCat.{0}) [Nonempty T] :
    value M T ⊗[U.obj point] U.obj two →ₗ[U.obj point] A ⊗[U.obj point] value M T :=
  (TensorProduct.comm (U.obj point) _ _).toLinearMap ∘ₗ φ.lTensor (value M T)

variable (hst hU) in
/-- Contract the last added point. -/
noncomputable def contract (T : FintypeCat.{0}) [Nonempty T] (t : T) :
    A ⊗[U.obj point] value M ((appendRight point).obj T) →ₗ[A] A ⊗[U.obj point] value M T :=
  (integrate M φ T ∘ₗ (LinearEquiv.ofBijective _
    (bijective_glueValue (hst := hst) (hU := hU) M hM T t)).symm.toLinearMap).liftBaseChange A

/-- The contraction on a glued tensor. -/
theorem contract_tmul_glue (T : FintypeCat.{0}) [Nonempty T] (t : T) (a : A) (m : value M T)
    (h : U.obj two) :
    contract hst M hU hM φ T t (a ⊗ₜ glueValue hst M T t (m ⊗ₜ h)) =
      (a * φ h) ⊗ₜ m := by
  simp only [contract, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.ofBijective_symm_apply_apply]
  simp [integrate, TensorProduct.smul_tmul']

/-- Contractions are natural. -/
theorem fibreMap_contract {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (f : S ⟶ T) (s : S)
    (z : A ⊗[U.obj point] value M ((appendRight point).obj S)) :
    fibreMap hst M A f (contract hst M hU hM φ S s z) =
      contract hst M hU hM φ T (f s) (fibreMap hst M A ((appendRight point).map f) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    obtain ⟨w, rfl⟩ := (bijective_glueValue (hst := hst) (hU := hU) M hM S s).2 m
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul m h =>
      have : restrictMap M ((appendRight point).map f) (glueValue hst M S s (m ⊗ₜ h)) =
          glueValue hst M T (f s) (restrictMap M f m ⊗ₜ h) := by
        rw [glueValue_tmul, glueValue_tmul, restrictMap_smul, restrictMap_comp, restrictMap_comp]
        congr 1
        exact AlgHom.congr_fun (mapHom_edgeHom hst ((appendRight point).map f) (pt S) (old s)) h
      rw [contract_tmul_glue, fibreMap_tmul, fibreMap_tmul, this, contract_tmul_glue]
    | add p q hp hq => simp only [map_add, tmul_add] at hp hq ⊢; rw [hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

variable {φ} (hφ : ∀ h, ρ (φ h) =
  φ.rTensor (U.obj two) (comulHom hst hU h))

include hφ in
/-- Twisting commutes with contracting. -/
theorem twist_contract {T : FintypeCat.{0}} [Nonempty T] (x y : T)
    (z : A ⊗[U.obj point] value M ((appendRight point).obj T)) :
    twist hst M ρ x y (contract hst M hU hM φ T y z) =
      contract hst M hU hM φ T x (twist hst M ρ (old x) (old y) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    obtain ⟨w, rfl⟩ := (bijective_glueValue (hst := hst) (hU := hU) M hM T y).2 m
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul m h =>
      rw [contract_tmul_glue, twist_tmul, twist_tmul, map_mul]
      -- split the edge from the new point to `y` at `x`
      let Ψ : U.obj two ⊗[U.obj point] U.obj two →ₗ[U.obj point] A ⊗[U.obj point] U.obj T :=
        TensorProduct.map φ (edgeHom hst x y).toLinearMap
      have hy : edgeCoact hst ρ x y (φ h) = Ψ (comulHom hst hU h) := by
        rw [edgeCoact, AlgHom.comp_apply, hφ]
        induction comulHom hst hU h using TensorProduct.induction_on with
        | zero => simp
        | tmul g g' => simp [Ψ]
        | add p q hp hq => simp only [map_add, hp, hq]
      have he : edgeHom hst (pt T) (old y) h =
          path hst (pt T) (old x) (old y) (comulHom hst hU h) :=
        (AlgHom.congr_fun (path_comulHom hst hU (pt T) (old x) (old y)) h).symm
      rw [hy, glueValue_tmul, he]
      have hx : edgeCoact hst ρ (old x) (old y) a = Algebra.TensorProduct.map (AlgHom.id (U.obj point) A)
          (mapHom hst (inlHom T point)) (edgeCoact hst ρ x y a) := by
        simp only [edgeCoact, AlgHom.comp_apply]
        induction ρ a using TensorProduct.induction_on with
        | zero => simp
        | tmul b v => simp [← AlgHom.comp_apply (mapHom hst _), mapHom_edgeHom]; rfl
        | add p q hp hq => simp only [map_add, hp, hq]
      rw [hx]
      induction comulHom hst hU h using TensorProduct.induction_on with
      | zero => simp [actOn]
      | tmul g g' =>
        induction edgeCoact hst ρ x y a using TensorProduct.induction_on with
        | zero => simp
        | tmul b v =>
          simp only [Ψ, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
            actOn_tmul, path, Algebra.TensorProduct.productMap_apply_tmul, smul_smul]
          have : (mapHom hst (inlHom T point) v * (edgeHom hst (pt T) (old x) g *
              edgeHom hst (old x) (old y) g')) • restrictMap M (inlHom T point) m =
              glueValue hst M T x (((v * edgeHom hst x y g') • m) ⊗ₜ g) := by
            rw [glueValue_tmul, restrictMap_smul, ← mapHom_apply hst (inlHom T point), map_mul,
              ← AlgHom.comp_apply (mapHom hst (inlHom T point)), mapHom_edgeHom, smul_smul]
            exact congrArg (· • restrictMap M (inlHom T point) m) (mul_left_comm _ _ _)
          rw [this, contract_tmul_glue, mul_comm b]
        | add p q hp hq => simp only [map_add, add_mul, hp, hq]
      | add p q hp hq =>
        rw [map_add, mul_add, map_add, hp, hq, map_add, add_smul, actOn_add, map_add]
    | add p q hp hq => simp only [map_add, tmul_add] at hp hq ⊢; rw [hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

variable (hφ₁ : φ 1 = 1)

variable (hst ρ hU φ) in
/-- Twist the added point into a new one and contract it. -/
noncomputable def retraction (S : FintypeCat.{0}) :
    A ⊗[U.obj point] value M ((appendRight point).obj S) →ₗ[U.obj point]
      A ⊗[U.obj point] value M ((appendRight point).obj S) :=
  (contract hst M hU hM φ ((appendRight point).obj S) (pt S)).restrictScalars (U.obj point) ∘ₗ
    twist hst M ρ (ptOld S) (pt ((appendRight point).obj S)) ∘ₗ
      (fibreMap hst M A (skipFirst S)).restrictScalars (U.obj point)

include hρ hφ in
/-- The retraction lands in the twisted module. -/
theorem retraction_mem (S : FintypeCat.{0})
    (z : A ⊗[U.obj point] value M ((appendRight point).obj S)) :
    retraction hst M ρ hU hM φ S z ∈ twisted hst M ρ S := by
  rw [mem_twisted]
  simp only [retraction, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [fibreMap_contract, fibreMap_contract, ← twist_fibreMap, ← twist_fibreMap]
  refine Eq.trans ?_ (twist_contract (ρ := ρ) M hM hφ _ _ _).symm
  refine congrArg _ ?_
  refine Eq.trans ?_ (twist_twist M hρ _ _ _ _).symm
  exact congrArg _ (fibreMap_congr hst M (by ext (x | x) <;> rfl) z)

include hφ₁ in
/-- The retraction fixes the twisted module. -/
theorem retraction_eq (S : FintypeCat.{0})
    {z : A ⊗[U.obj point] value M ((appendRight point).obj S)} (hz : z ∈ twisted hst M ρ S) :
    retraction hst M ρ hU hM φ S z = z := by
  simp only [retraction, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [← (mem_twisted M).1 hz]
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    have : restrictMap M (inlHom ((appendRight point).obj S) point) m =
        glueValue hst M ((appendRight point).obj S) (pt S) (m ⊗ₜ 1) := by simp
    rw [fibreMap_tmul, this, contract_tmul_glue, hφ₁, mul_one]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The retraction is linear over the invariants. -/
theorem retraction_smul (S : FintypeCat.{0}) (r : invariants ρ)
    (z : A ⊗[U.obj point] value M ((appendRight point).obj S)) :
    retraction hst M ρ hU hM φ S ((r : A) • z) =
      (r : A) • retraction hst M ρ hU hM φ S z := by
  simp only [retraction, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [map_smul, twist_smul hst M ρ _ _ r.2, map_smul]

/-- The retraction is natural. -/
theorem retraction_natural {S T : FintypeCat.{0}} (f : S ⟶ T)
    (z : A ⊗[U.obj point] value M ((appendRight point).obj S)) :
    retraction hst M ρ hU hM φ T
        (fibreMap hst M A ((appendRight point).map f) z) =
      fibreMap hst M A ((appendRight point).map f)
        (retraction hst M ρ hU hM φ S z) := by
  simp only [retraction, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [fibreMap_contract, ← twist_fibreMap]
  refine congrArg _ (congrArg _ ?_)
  exact fibreMap_congr hst M (by ext (x | x) <;> rfl) z

/-- The retraction of the untwisted functor onto the twisted one. -/
noncomputable def retractionHom : coinduced hst M ρ ⟶ twistedFunctor hst M ρ where
  app S := ModuleCat.ofHom
    { toFun := fun z ↦ ⟨retraction hst M ρ hU hM φ S z,
        retraction_mem (hst := hst) (ρ := ρ) (hU := hU) M hρ hM hφ S z⟩
      map_add' := fun z w ↦ Subtype.ext (map_add _ z w)
      map_smul' := fun r z ↦ Subtype.ext (retraction_smul M hM S r z) }
  naturality S T f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    exact Subtype.ext (retraction_natural M hM f z)

include hφ₁ in
/-- The twisted module is a retract of the untwisted one. -/
theorem twistedInclusion_comp_retractionHom :
    twistedInclusion hst M ρ ≫ retractionHom M hρ hM hφ = 𝟙 _ := by
  refine NatTrans.ext (funext fun S ↦ ModuleCat.hom_ext (LinearMap.ext fun w ↦ ?_))
  exact Subtype.ext (retraction_eq M hM hφ₁ S w.2)

end Retraction

end DerivedGeometry.SupportConditions.GroupNerve
