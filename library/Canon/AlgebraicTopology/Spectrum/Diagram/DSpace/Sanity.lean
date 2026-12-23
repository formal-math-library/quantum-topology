import Canon.AlgebraicTopology.Spectrum.Diagram.DSpace
import Canon.AlgebraicTopology.Spectrum.Diagram.DSpaceClosure
import Canon.Topology.Category.CompactlyGenerated.Pointed.Sanity
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.UnitInterval
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Tests for based continuous functors
-/

namespace HomotopicalAlgebra.DiagramSpace.DSpaceTests

universe u u₁

open CategoryTheory Limits Topology TopologicalSpace unitInterval

section General
variable {D : Type u₁} [Category.{u} D] [HasZeroMorphisms D]
  [∀ a b : D, TopologicalSpace (a ⟶ b)]

/-- The base object goes to a one-point space. -/
theorem subsingleton_obj_of_isZero (X : DSpace D) {a : D} (ha : IsZero a) :
    Subsingleton (X.obj.obj a).right :=
  ⟨fun x y => by
    have h : ∀ z : (X.obj.obj a).right, z = (X.obj.obj a).pt := fun z => by
      have := X.property.1.map_zero a a z
      rwa [← ha.eq_of_src (𝟙 a) 0, X.obj.map_id] at this
    rw [h x, h y]⟩

/-- With discrete morphism spaces continuity is no condition: every functor preserving zero
morphisms, with compactly generated values, is a `D`-space. -/
theorem isBasedContinuous_of_discrete [∀ a b : D, DiscreteTopology (a ⟶ b)]
    (X : D ⥤ PointedTopCat.{u})
    (h0 : ∀ (a b : D) (x : (X.obj a).right), (X.map (0 : a ⟶ b)).right.hom x = (X.obj b).pt)
    (hk : ∀ a : D, UCompactlyGeneratedSpace.{u} (X.obj a).right) : IsBasedContinuous X :=
  ⟨h0, hk, fun a b => continuous_from_compactlyGenerated _ fun S g =>
    ((continuous_prod_of_discrete_left
      (f := fun p : (a ⟶ b) × (X.obj a).right => (X.map p.1).right.hom p.2)).2
        fun φ => (X.map φ).right.hom.continuous).comp g.continuous⟩

/-- The functor `e ↦ D(d, e)`, based at the zero morphism, for continuous composition. -/
def representable (hc : ∀ a b c : D, Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2)
    (d : D) : D ⥤ PointedTopCat.{u} where
  obj e := PointedTopCat.of (d ⟶ e) 0
  map {a b} φ := Under.homMk (TopCat.ofHom ⟨fun g => g ≫ φ,
      (hc d a b).comp (continuous_id.prodMk continuous_const)⟩) (by ext ⟨⟩; exact zero_comp)
  map_id a := by ext g; exact Category.comp_id g
  map_comp φ ψ := by ext g; exact (Category.assoc g φ ψ).symm

/-- When composition is continuous and the morphism spaces are compactly generated, every
represented functor is a `D`-space. -/
theorem isBasedContinuous_representable
    (hc : ∀ a b c : D, Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2)
    [∀ a b : D, UCompactlyGeneratedSpace.{u} (a ⟶ b)] (d : D) :
    IsBasedContinuous (representable hc d) where
  map_zero a b g := comp_zero
  compactlyGenerated_obj a := inferInstanceAs (UCompactlyGeneratedSpace.{u} (d ⟶ a))
  continuous_action a b := continuous_from_compactlyGenerated _ fun S g =>
    (hc d a b).comp ((continuous_snd.comp g.continuous).prodMk (continuous_fst.comp g.continuous))

/-- So with weak Hausdorff morphism spaces every represented functor is an object of the category
of `D`-spaces. -/
theorem exists_dSpace_representable
    (hc : ∀ a b c : D, Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2)
    [∀ a b : D, UCompactlyGeneratedSpace.{u} (a ⟶ b)]
    (hw : ∀ a b : D, WeakHausdorffSpace.{u} (a ⟶ b)) (d : D) :
    ∃ X : DSpace D, X.obj = representable hc d :=
  ⟨⟨_, isBasedContinuous_representable hc d, fun e => hw d e⟩, rfl⟩

/-- With compactly generated morphism spaces and a base object `Z`, a functor is based and
continuous exactly when its values are k-spaces, `Z` goes to a one-point space, and each map
`D(a, b) → C(X a, X b)` is continuous for the compact-open topology. -/
theorem isBasedContinuous_iff_continuous_map [∀ a b : D, UCompactlyGeneratedSpace.{u} (a ⟶ b)]
    {Z : D} (hZ : IsZero Z) (X : D ⥤ PointedTopCat.{u}) :
    IsBasedContinuous X ↔ (∀ a, UCompactlyGeneratedSpace.{u} (X.obj a).right) ∧
      Subsingleton (X.obj Z).right ∧
        ∀ a b, Continuous fun φ : a ⟶ b => (X.map φ).right.hom := by
  refine ⟨fun hX => ⟨hX.compactlyGenerated_obj, ⟨fun x y => ?_⟩, fun a b => ?_⟩,
    fun ⟨hk, hs, hc⟩ => IsBasedContinuous.mk' (fun a b x => ?_) hk fun a b S α => ?_⟩
  · have h : ∀ z : (X.obj Z).right, z = (X.obj Z).pt := fun z => by
      have := hX.map_zero Z Z z
      rwa [← hZ.eq_of_src (𝟙 Z) 0, X.map_id] at this
    rw [h x, h y]
  · exact continuous_from_uCompactlyGeneratedSpace _ fun L g =>
      ContinuousMap.continuous_of_continuous_uncurry _
        ((hX.continuous_map_family L g).comp continuous_swap)
  · have e : (0 : a ⟶ b) = hZ.from_ a ≫ hZ.to_ b := by
      rw [hZ.eq_of_tgt (hZ.from_ a) 0, zero_comp]
    rw [e, X.map_comp]
    exact (congrArg (X.map (hZ.to_ b)).right.hom (hs.elim _ _)).trans
      (ConcreteCategory.congr_hom (Under.w (X.map (hZ.to_ b))) PUnit.unit)
  · have := hk a
    refine continuous_prod_of_probes fun L g => ?_
    let Φ : C(S, C(L, (X.obj b).right)) :=
      ⟨fun s => (X.map (α s)).right.hom.comp g,
        (ContinuousMap.continuous_precomp g).comp ((hc a b).comp α.continuous)⟩
    exact (ContinuousMap.continuous_uncurry_of_continuous Φ).comp continuous_swap

/-- So, as in the source, a `D`-space is exactly a functor to based weak Hausdorff k-spaces that
sends the base object to a point and is continuous on each morphism space. -/
theorem exists_dSpace_iff_continuous_map [∀ a b : D, UCompactlyGeneratedSpace.{u} (a ⟶ b)]
    {Z : D} (hZ : IsZero Z) (X : D ⥤ PointedTopCat.{u}) :
    (∃ Y : DSpace D, Y.obj = X) ↔ (∀ a, UCompactlyGeneratedSpace.{u} (X.obj a).right ∧
      WeakHausdorffSpace.{u} (X.obj a).right) ∧ Subsingleton (X.obj Z).right ∧
        ∀ a b, Continuous fun φ : a ⟶ b => (X.map φ).right.hom := by
  constructor
  · rintro ⟨⟨X, hX, hw⟩, rfl⟩
    obtain ⟨hk, hs, hc⟩ := (isBasedContinuous_iff_continuous_map hZ X).1 hX
    exact ⟨fun a => ⟨hk a, hw a⟩, hs, hc⟩
  · rintro ⟨hkw, hs, hc⟩
    exact ⟨⟨X, (isBasedContinuous_iff_continuous_map hZ X).2 ⟨fun a => (hkw a).1, hs, hc⟩,
      fun a => (hkw a).2⟩, rfl⟩

/-- The maps from a represented functor to a `D`-space correspond to the points of its value at
the representing object, by evaluation at the identity. -/
theorem bijective_eval_representable
    (hc : ∀ a b c : D, Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2)
    [∀ a b : D, UCompactlyGeneratedSpace.{u} (a ⟶ b)] (d : D) (X : DSpace D) :
    Function.Bijective fun η : representable hc d ⟶ X.obj =>
      ((η.app d).right.hom (𝟙 d) : (X.obj.obj d).right) := by
  refine ⟨fun η θ h => ?_, fun x => ?_⟩
  · ext e g
    have hη : ∀ ζ : representable hc d ⟶ X.obj,
        (ζ.app e).right.hom g = (X.obj.map g).right.hom ((ζ.app d).right.hom (𝟙 d)) := fun ζ =>
      (congrArg (fun y => (ζ.app e).right.hom y) (Category.id_comp g)).symm.trans
        (congrArg (fun k => k.right.hom (𝟙 d)) (ζ.naturality g))
    exact (hη η).trans ((congrArg _ h).trans (hη θ).symm)
  · refine ⟨{ app := fun e => Under.homMk (TopCat.ofHom
        ⟨fun g => (X.obj.map g).right.hom x, ?_⟩) ?_, naturality := fun a b φ => ?_ }, ?_⟩
    · exact continuous_from_uCompactlyGeneratedSpace _ fun L g =>
        (X.property.1.continuous_map_family L g).comp (Continuous.prodMk_right x)
    · ext ⟨⟩
      exact X.property.1.map_zero d e x
    · ext g
      exact congrArg (fun k => k.right.hom x) (X.obj.map_comp g φ)
    · exact congrArg (fun k => k.right.hom x) (X.obj.map_id d)

end General

section OneObject
variable {M : Type} [MonoidWithZero M] [TopologicalSpace M]

/-- The one-object category of a monoid with zero has zero morphisms. -/
@[instance_reducible]
def zeroMorphisms (M : Type) [MonoidWithZero M] : HasZeroMorphisms (SingleObj M) where
  zero _ _ := ⟨(0 : M)⟩
  comp_zero f _ := zero_mul (f : M)
  zero_comp _ {_ _} f := mul_zero (f : M)

/-- The morphism space of the one-object category of a topological monoid. -/
@[instance_reducible]
def homSpace (M : Type) [Monoid M] [TopologicalSpace M] :
    ∀ a b : SingleObj M, TopologicalSpace (a ⟶ b) := fun _ _ => ‹TopologicalSpace M›

attribute [local instance] zeroMorphisms homSpace

/-- The functor on the one-object category of `M` given by a based action of `M` on a space. -/
def ofAction {A : Type} [TopologicalSpace A] (x₀ : A) (act : M → C(A, A))
    (h₁ : ∀ a, act 1 a = a) (hm : ∀ r s a, act (s * r) a = act s (act r a))
    (hx : ∀ r, act r x₀ = x₀) : SingleObj M ⥤ PointedTopCat.{0} where
  obj _ := PointedTopCat.of A x₀
  map r := Under.homMk (TopCat.ofHom (act r)) (by ext ⟨⟩; exact hx r)
  map_id _ := by ext a; exact h₁ a
  map_comp r s := by ext a; exact hm r s a

/-- The interval based at `0`, with the interval acting by multiplication. -/
def scaling : SingleObj I ⥤ PointedTopCat.{0} :=
  ofAction (0 : I) (fun r => ⟨fun x => r * x, continuous_const.mul continuous_id⟩)
    one_mul (fun r s a => mul_assoc s r a) mul_zero

/-- A `D`-space over a category whose morphism space is not discrete: the interval, scaled by
itself. -/
theorem isBasedContinuous_scaling : IsBasedContinuous scaling where
  map_zero _ _ x := @zero_mul I _ x
  compactlyGenerated_obj _ := inferInstanceAs (UCompactlyGeneratedSpace.{0} I)
  continuous_action _ _ := continuous_from_compactlyGenerated _ fun _ g =>
    ((continuous_fst.mul continuous_snd : Continuous fun p : I × I => p.1 * p.2)).comp g.continuous

open scoped Classical in
/-- Two points, based at `false`, on which a scalar acts as the identity unless it is zero. -/
noncomputable def signAction : SingleObj I ⥤ PointedTopCat.{0} :=
  ofAction false (fun r => ⟨fun x => x && !decide (r = 0), continuous_of_discreteTopology⟩)
    (fun a => by simp) (fun r s a => by by_cases hr : r = 0 <;> by_cases hs : s = 0 <;>
      simp [hr, hs]) (fun r => by simp)

/-- A functor sending zero to the constant map, with discrete values and every map continuous, is
no `D`-space when its action jumps at zero. -/
theorem not_isBasedContinuous_signAction : ¬ IsBasedContinuous signAction := by
  intro h
  classical
  have hf := h.continuous_map_family (a := SingleObj.star I) (b := SingleObj.star I)
    (CompHaus.of I) ⟨fun r => r, continuous_id⟩
  let val : I → Bool := fun r =>
    (signAction.map (X := SingleObj.star I) (Y := SingleObj.star I) r).right.hom true
  have hc : Continuous val := hf.comp ((continuous_const (y := true)).prodMk continuous_id)
  have hopen : IsOpen ({0} : Set I) := by
    have h0 := (isOpen_discrete ({false} : Set Bool)).preimage hc
    convert h0 using 1
    ext r
    change r = 0 ↔ (true && !decide (r = 0)) = false
    simp
  rcases isClopen_iff.1 ⟨isClosed_singleton, hopen⟩ with h | h
  · exact Set.singleton_ne_empty _ h
  · exact zero_ne_one' I (h ▸ Set.mem_univ (1 : I) : (1 : I) ∈ ({0} : Set I)).symm

/-- The identity action on two points is continuous, but is no `D`-space: it does not send zero
to the base map. -/
theorem not_isBasedContinuous_trivialAction :
    ¬ IsBasedContinuous (ofAction (M := I) false (fun _ => ContinuousMap.id Bool)
      (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)) := fun h =>
  Bool.noConfusion (h.map_zero (SingleObj.star I) (SingleObj.star I) true : true = false)

/-- Two points with the indiscrete topology, with the action of the interval by the identity off
zero, give a based continuous functor with k-space values that is no `D`-space: the values are
not weak Hausdorff. -/
theorem exists_isBasedContinuous_not_dSpace :
    ∃ X : SingleObj I ⥤ PointedTopCat.{0},
      IsBasedContinuous X ∧ ¬ IsDSpace X := by
  classical
  let : TopologicalSpace Bool := ⊤
  let act : I → C(Bool, Bool) := fun r => ⟨fun x => x && !decide (r = 0), continuous_top⟩
  refine ⟨ofAction false act (fun a => by simp [act]) (fun r s a => by
    by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp [act, hr, hs]) (fun r => by simp [act]),
    ⟨fun _ _ x => ?_, fun _ => ?_, fun _ _ => continuous_top⟩, ?_⟩
  · have key : ∀ y : Bool, (y && !decide ((0 : I) = 0)) = false := fun y => by simp
    exact key x
  · change UCompactlyGeneratedSpace.{0} Bool
    infer_instance
  · intro hD
    have h := hD.2 (SingleObj.star I)
    have hc : IsClosed (Set.range fun _ : CompHaus.of PUnit => false) :=
      h.isClosed_range (CompHaus.of PUnit) (ContinuousMap.const _ false)
    rcases (TopologicalSpace.isOpen_top_iff _).1 hc.isOpen_compl with h0 | h0
    · exact Set.eq_empty_iff_forall_notMem.1 h0 true fun ⟨_, e⟩ => Bool.noConfusion e
    · exact (h0.symm ▸ Set.mem_univ false :
        false ∈ (Set.range fun _ : CompHaus.of PUnit => false)ᶜ) ⟨PUnit.unit, rfl⟩

end OneObject

section NotCompactlyGenerated

attribute [local instance] zeroMorphisms homSpace
open CGWHTop.Sanity in
/-- Compact generation of the values is a condition: the monoid `{0, 1}`, acting on the reals
with the cocountable topology by the base map and the identity, gives no `D`-space. -/
theorem exists_not_isBasedContinuous_cocountable :
    ∃ (X : SingleObj (ZMod 2) ⥤ PointedTopCat.{0}),
      letI : TopologicalSpace (ZMod 2) := ⊥
      (∀ a b (x : (X.obj a).right), (X.map (0 : a ⟶ b)).right.hom x = (X.obj b).pt) ∧
        ¬ IsBasedContinuous X := by
  let : TopologicalSpace (Cocountable ℝ) := Cocountable.topologicalSpace ℝ
  let : TopologicalSpace (ZMod 2) := ⊥
  classical
  let act : ZMod 2 → C(Cocountable ℝ, Cocountable ℝ) := fun r =>
    if r = 0 then ContinuousMap.const _ (Cocountable.of 0) else ContinuousMap.id _
  have hm : ∀ r s a, act (s * r) a = act s (act r a) := by
    intro r s a
    have : r ≠ 0 → s ≠ 0 → s * r ≠ 0 := by revert r s; decide
    by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp [act, hr, hs, this]
  refine ⟨ofAction (Cocountable.of (0 : ℝ)) act (fun a => by simp [act]) hm
    (fun r => by by_cases hr : r = 0 <;> simp [act, hr]), fun a b x => ?_, fun h =>
    not_uCompactlyGeneratedSpace_cocountable (h.compactlyGenerated_obj (SingleObj.star _))⟩
  change act 0 x = Cocountable.of 0
  simp [act]
  rfl

end NotCompactlyGenerated

end HomotopicalAlgebra.DiagramSpace.DSpaceTests
