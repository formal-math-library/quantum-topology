/-
Tests for twisted field theories.
-/
import Canon.FurtherTheory.StolzTeichner.FieldTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.Families
import Canon.Lemmas.FurtherTheory.StolzTeichner.LabelTensor
import Canon.Lemmas.FurtherTheory.StolzTeichner.Negative
import Canon.Lemmas.FurtherTheory.StolzTeichner.TorusValue
import Canon.Lemmas.FurtherTheory.StolzTeichner.UntwistedGroupoid
import Canon.Lemmas.FurtherTheory.StolzTeichner.ZeroTheory
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.FurtherTheory.StolzTeichner.Untwisted

/-!
# Tests for twisted field theories

The field theories of the constant twist are the symmetric monoidal functors on the bordisms, and
one of them is constant.  A field theory has a partition function: one value at each closed surface
and section of the twist, which is natural in the parameter space, turns gluing and disjoint union
into products, and is the same for isomorphic theories.  Other twists have `n` field theories with
linearly independent values.  Field theories form a groupoid, in which different theories can be
isomorphic.  Tensor products are unique up to isomorphism and multiply twists and values.  Pullback
is a functor of these groupoids, and respects identities and composites of smooth maps, as that of
twists does; on untwisted theories it is the composition with the map of bordisms.  The pullback of
a theory or twist at a surface depends on the image of the surface.  Concordance is the relation
between the slices of a theory over the cylinder at two times; it is symmetric, weaker than
isomorphism and preserved by pullback.  Concordant theories have the same values at periodic tori,
so that not all theories are concordant.
-/

noncomputable section

namespace FurtherTheory

open TopologicalSpace Set ModuleSheaf
open scoped CategoryTheory Manifold ContDiff

namespace FieldTheorySanity

variable {E F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {H G G' : Type} [TopologicalSpace H]
  [TopologicalSpace G] [TopologicalSpace G'] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F G} [J.Boundaryless] {K : ModelWithCorners ℝ F' G'} [K.Boundaryless]
  {X Y Z : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y]
  [T2Space Y] [SecondCountableTopology Y] [TopologicalSpace Z] [ChartedSpace G' Z]
  [IsManifold K ∞ Z] [T2Space Z] [SecondCountableTopology Z] {T : Twist.{0} K Z}
  {g : C^∞⟮I, X; K, Z⟯} (Φ Ψ : FieldTheory T I X g) {S' S : CSManifold.{0}}

/-- The constant twist has a field theory that gives every collar the functions. -/
theorem exists_constant : ∃ (T : Twist.{0} 𝓘(ℝ, Unit) Unit) (Φ : FieldTheory T 𝓘(ℝ) ℝ),
    ∀ {S : CSManifold.{0}} (A : Collar.Over 𝓘(ℝ) ℝ S),
      ∃ e : Hom (.id S) (functionsSheaf S) (Φ.obj A), ∀ U, Function.Bijective (e.app U) :=
  ⟨constantTwist _ _, constantTheory _, fun _ => ⟨Hom.id _, fun _ => Function.bijective_id⟩⟩

/-- The groupoid of the field theories of the constant twist is isomorphic to that of the untwisted
ones, which assign a linear map to a bordism: a functor between them is bijective on field theories
and on isomorphisms. -/
theorem bijective_untwist : Function.Bijective (untwistFunctor.{0} (I := I) (X := X) g).obj ∧
    ∀ Φ Ψ : FieldTheory (constantTwist.{0} K Z) I X g, Function.Bijective
      fun e : Φ ⟶ Ψ => (untwistFunctor g).map e :=
  ⟨bijective_untwistFunctor_obj g, bijective_untwistFunctor_map g⟩

/-- The unit of an empty collar over a nonempty parameter space is not zero. -/
theorem unit_ne_zero [Nonempty S.space] (A : Collar.Over I X S) (h : IsEmpty A.1.core.space) :
    Φ.unit A h ≠ 0 := by
  intro h'
  have := nontrivial_functions (S := S) (U := ⊤) (x := Classical.arbitrary _) trivial
  let := S.functionsTopology ⊤
  have e := (Φ.isFreeOn_unit A h ⊤).injective
  refine zero_ne_one (@e (0 : S.functions ⊤) (1 : S.functions ⊤) ?_)
  simp [h']

section Values

variable {A₀ A₁ : Collar.Over I X S} (B : Bordism.Over A₀ A₁) (h₀ : IsEmpty A₀.1.core.space)
  (h₁ : IsEmpty A₁.1.core.space)

/-- The function `r` is the value of the field theory at the closed surface `B` with the section `x`
of the twist. -/
def IsValue (x : ((T.pullback g).obj B).sections ⊤) (r : S.functions ⊤) : Prop :=
  (Φ.act B).app ⊤ x (Φ.unit A₀ h₀) = r • Φ.unit A₁ h₁

/-- The partition function: a field theory has one value at a closed surface and a section of the
twist. -/
theorem existsUnique_value (x : ((T.pullback g).obj B).sections ⊤) :
    ∃! r, IsValue Φ B h₀ h₁ x r := by
  let := S.functionsTopology ⊤
  have e := Φ.isFreeOn_unit A₁ h₁ ⊤
  rw [(Φ.obj A₁).restrict_refl] at e
  obtain ⟨r, hr⟩ := e.surjective ((Φ.act B).app ⊤ x (Φ.unit A₀ h₀))
  exact ⟨r, hr.symm, fun r' hr' => e.injective (hr'.symm.trans hr.symm)⟩

/-- The value at the empty surface is one. -/
theorem value_refl {A : Collar.Over I X S} (h : IsEmpty A.1.core.space) :
    IsValue Φ (.refl A) h h ((T.pullback g).one A) 1 := by
  have k := Φ.one_act A ⊤ (Φ.unit A h)
  rw [((T.pullback g).obj _).restrict_refl] at k
  exact k.trans (one_smul (S.functions ⊤) _).symm

/-- Maps of collars over one parameter space induce isomorphisms. -/
theorem bijective_map {A' A : Collar.Over I X S}
    (φ : Bordism.Over.Map (.id S) (.refl A') (.refl A)) (U) :
    Function.Bijective ((Φ.map φ).app U) := by
  let L' : Hom (.id S) (Φ.obj A) (Φ.obj A') :=
    { app := (Φ.map φ).app
      continuous := (Φ.map φ).continuous
      natural := (Φ.map φ).natural
      app_smul := (Φ.map φ).app_smul
      app_parity := (Φ.map φ).app_parity }
  obtain ⟨L, hL, -⟩ := Φ.isPullback_map φ (Φ.obj A)
    ⟨fun _ => .id _, fun _ => continuous_id, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  have e : L'.comp L = Hom.id _ := (Φ.isPullback_map φ _ (Φ.map φ)).unique
    (fun U x => congrArg ((Φ.map φ).app U) (hL U x)) fun _ _ => rfl
  exact Function.bijective_iff_has_inverse.2 ⟨L.app U, hL U,
    fun x => congrArg (fun L : Hom (.id S) (Φ.obj A') (Φ.obj A') => L.app U x) e⟩

/-- The unit of a disjoint union of collars with empty core is the product of the units. -/
theorem union_unit {A A' A'' : Collar.Over I X S}
    (w : Bordism.Over.Union (.refl A) (.refl A') (.refl A'')) (h : IsEmpty A.1.core.space)
    (h' : IsEmpty A'.1.core.space) (h'' : IsEmpty A''.1.core.space) :
    (Φ.union w).app ⊤ (Φ.unit A h) (Φ.unit A' h') = Φ.unit A'' h'' := by
  let φ : Bordism.Over.Map (.id S) (.refl A') (.refl A'') :=
    ⟨w.right, w.right.isFibrewise_of_isEmpty, w.isOver_right⟩
  refine (bijective_map Φ φ ⊤).1 ?_
  have k := Φ.unit_union w h φ rfl ⊤ (Φ.unit A' h')
  rw [(Φ.obj A).restrict_refl] at k
  exact k.trans (Φ.map_unit φ h' h'').symm

section

variable {T : Twist.{0} I X} (Φ : FieldTheory T I X ContMDiffMap.id)

/-- The values at a closed surface form one map from the sections of the twist to the functions. -/
theorem existsUnique_partition : ∃! Z : Hom (.id S) (T.obj B) (functionsSheaf S),
    ∀ (U : Opens S.space) x, (Φ.act B).app U x ((Φ.obj A₀).restrict le_top (Φ.unit A₀ h₀)) =
      (show S.functions U from Z.app U x) • (Φ.obj A₁).restrict le_top (Φ.unit A₁ h₁) := by
  refine ⟨Φ.partition B h₀ h₁, fun U x => (Φ.partition_smul B h₀ h₁ x).symm, fun Z hZ => ?_⟩
  refine Hom.ext_app fun U x => ?_
  let := S.functionsTopology U
  exact (Φ.isFreeOn_unit A₁ h₁ U).injective ((hZ U x).symm.trans (Φ.partition_smul B h₀ h₁ x).symm)

/-- Values are natural in the parameter space. -/
theorem value_map {f : CSManifold.Hom S' S} {A₀' A₁' : Collar.Over I X S'}
    {B' : Bordism.Over A₀' A₁'} {B : Bordism.Over A₀ A₁} (φ : Bordism.Over.Map f B' B)
    (h₀' : IsEmpty A₀'.1.core.space) (h₁' : IsEmpty A₁'.1.core.space)
    {x : (T.obj B).sections ⊤} {r : S.functions ⊤} (hr : IsValue Φ B h₀ h₁ x r) :
    IsValue Φ B' h₀' h₁' ((T.map φ).app ⊤ x) (f.onGlobal r) := by
  have k := Φ.map_act φ φ.source φ.target rfl rfl ⊤ x (Φ.unit A₀ h₀)
  rw [hr, Φ.map_unit φ.source h₀' h₀, (Φ.map φ.target).app_smul, Φ.map_unit φ.target h₁' h₁] at k
  exact k.symm.trans (congrArg (fun r : S'.functions ⊤ => r • Φ.unit A₁' h₁')
    (S'.restrict_refl ⊤ _).symm)

/-- Values multiply when closed surfaces are glued along collars with empty core. -/
theorem value_glue {A₂ : Collar.Over I X S} {B₁ : Bordism.Over A₀ A₁} {B₂ : Bordism.Over A₁ A₂}
    {B : Bordism.Over A₀ A₂} (k : Bordism.Over.Gluing B₁ B₂ B) (h₂ : IsEmpty A₂.1.core.space)
    {x₁ : (T.obj B₁).sections ⊤} {x₂ : (T.obj B₂).sections ⊤} {r₁ r₂ : S.functions ⊤}
    (hx : (T.obj B₂).parity ⊤ x₂ = x₂) (hr₁ : IsValue Φ B₁ h₀ h₁ x₁ r₁)
    (hr₂ : IsValue Φ B₂ h₁ h₂ x₂ r₂) :
    IsValue Φ B h₀ h₂ ((T.glue k).app ⊤ x₂ x₁) (r₁ * r₂) := by
  refine (Φ.glue_act k ⊤ x₂ x₁ _).trans ?_
  rw [hr₁, (Φ.act B₂).app_smul_right hx, hr₂, smul_smul]

/-- Values multiply under disjoint union. -/
theorem value_union {C₀ C₁ D₀ D₁ : Collar.Over I X S} {B : Bordism.Over A₀ A₁}
    {C : Bordism.Over C₀ C₁} {D : Bordism.Over D₀ D₁} (w : Bordism.Over.Union B C D)
    (k₀ : IsEmpty C₀.1.core.space) (k₁ : IsEmpty C₁.1.core.space) (l₀ : IsEmpty D₀.1.core.space)
    (l₁ : IsEmpty D₁.1.core.space) {x : (T.obj B).sections ⊤} {y : (T.obj C).sections ⊤}
    {r s : S.functions ⊤} (hy : (T.obj C).parity ⊤ y = y) (hr : IsValue Φ B h₀ h₁ x r)
    (hs : IsValue Φ C k₀ k₁ y s) :
    IsValue Φ D l₀ l₁ ((T.union w).app ⊤ x y) (r * s) := by
  have k := Φ.act_union w w.source w.target rfl rfl rfl rfl ⊤ x y (Φ.unit A₀ h₀) (Φ.unit C₀ k₀) 0 0
    (hy.trans (one_smul ℤ y).symm) ((Φ.parity_unit A₀ h₀).trans (one_smul ℤ _).symm)
  rw [hr, hs, mul_zero, pow_zero, one_smul, union_unit Φ w.source h₀ k₀ l₀,
    (Φ.union w.target).app_smul_left, (Φ.union w.target).app_smul_right (Φ.parity_unit A₁ h₁),
    union_unit Φ w.target h₁ k₁ l₁, smul_smul] at k
  exact k

end

end Values

section Iso

variable {Φ Ψ} {Θ : FieldTheory T I X g}

/-- Every field theory is isomorphic to itself. -/
theorem iso_refl (Φ : FieldTheory T I X g) : Nonempty (Φ.Iso Φ) :=
  ⟨⟨fun _ => Hom.id _, fun _ => Hom.id _, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩⟩

/-- The inverse of an isomorphism is an isomorphism. -/
theorem exists_inverse (e : Φ.Iso Ψ) : ∃ i : Ψ.Iso Φ, @i.hom = @e.inv := by
  refine ⟨⟨e.inv, e.hom, e.hom_inv, e.inv_hom, fun φ U x => ?_, fun B U x y => ?_,
    fun w U x y => ?_, fun A h => ?_⟩, rfl⟩
  · conv_lhs => rw [← e.hom_inv _ U x, ← e.hom_map, e.inv_hom]
  · conv_lhs => rw [← e.hom_inv _ U y, ← e.hom_act, e.inv_hom]
  · conv_lhs => rw [← e.hom_inv _ U x, ← e.hom_inv _ U y, ← e.hom_union, e.inv_hom]
  · rw [← e.hom_unit, e.inv_hom]

/-- An isomorphism of field theories is determined by its maps. -/
theorem iso_ext {e e' : Φ.Iso Ψ}
    (h : ∀ {S : CSManifold.{0}} (A : Collar.Over I X S), e.hom A = e'.hom A) : e = e' := by
  obtain ⟨k, l, kl, lk⟩ := e
  obtain ⟨k', l', kl', lk'⟩ := e'
  obtain rfl : @k = @k' := funext fun S => funext h
  obtain rfl : @l = @l' := funext fun S => funext fun A => Hom.ext_app fun U x =>
    (congrArg _ (lk' A U x).symm).trans (kl A U _)
  rfl

/-- Field theories form a groupoid: all their morphisms are invertible. -/
theorem isIso_hom (e : Φ ⟶ Ψ) : CategoryTheory.IsIso e := by
  obtain ⟨i, hi⟩ := exists_inverse e
  refine ⟨i, iso_ext fun A => Hom.ext_app fun U x => ?_, iso_ext fun A => Hom.ext_app fun U x => ?_⟩
  · exact (congrArg (fun l => (l A).app U ((e.hom A).app U x)) hi).trans (e.inv_hom A U x)
  · exact (congrArg (fun l => (e.hom A).app U ((l A).app U x)) hi).trans (e.hom_inv A U x)

/-- Isomorphic field theories have the same values. -/
theorem iso_value (e : Φ.Iso Ψ) {A₀ A₁ : Collar.Over I X S} {B : Bordism.Over A₀ A₁}
    {h₀ : IsEmpty A₀.1.core.space} {h₁ : IsEmpty A₁.1.core.space}
    {x : ((T.pullback g).obj B).sections ⊤} {r : S.functions ⊤} (hr : IsValue Φ B h₀ h₁ x r) :
    IsValue Ψ B h₀ h₁ x r := by
  have k := e.hom_act B ⊤ x (Φ.unit A₀ h₀)
  rw [hr, e.hom_unit] at k
  exact k.symm.trans (((e.hom A₁).app_smul ⊤ r _).trans (congrArg (r • ·) (e.hom_unit A₁ h₁)))

/-- The field theory with the opposite signs of all products and units. -/
def negative (Φ : FieldTheory T I X g) : FieldTheory T I X g :=
  { Φ with
    union := fun w => (Φ.union w).neg
    isTensor_union := fun w => (Φ.isTensor_union w).neg
    union_comm := fun w w' h h' U x y p q hx hy => (congrArg Neg.neg
      (Φ.union_comm w w' h h' U x y p q hx hy)).trans (smul_neg _ _).symm
    union_assoc := fun w₁₂ w w₂₃ w' h h' h'' U x y z => congrArg Neg.neg
      ((((Φ.union w).app U).map_neg₂ _ z).trans ((congrArg Neg.neg
        (Φ.union_assoc w₁₂ w w₂₃ w' h h' h'' U x y z)).trans (map_neg _ _).symm))
    map_union := fun w' w φ₁ φ₂ φ h h' U x y => (map_neg _ _).trans
      (congrArg Neg.neg (Φ.map_union w' w φ₁ φ₂ φ h h' U x y))
    act_union := fun w w₀ w₁ h₁ h₂ h₃ h₄ U x x' e e' p q hx he => (map_neg _ _).trans
      ((congrArg Neg.neg (Φ.act_union w w₀ w₁ h₁ h₂ h₃ h₄ U x x' e e' p q hx he)).trans
        (smul_neg _ _).symm)
    unit := fun A h => -Φ.unit A h
    isFreeOn_unit := fun A h => (Φ.isFreeOn_unit A h).neg
    map_unit := fun φ h' h => (map_neg _ _).trans (congrArg Neg.neg (Φ.map_unit φ h' h))
    unit_union := fun w h φ h' U x => by
      refine Eq.trans (congrArg ((Φ.map φ).app U) ?_) (Φ.unit_union w h φ h' U x)
      refine (congrArg (fun y => -(Φ.union w).app U y x) (map_neg _ _)).trans ?_
      exact (congrArg Neg.neg (LinearMap.map_neg₂ _ _ _)).trans (neg_neg _) }

/-- Every field theory is isomorphic to another one, by the multiplication by `-1`. -/
theorem exists_iso_ne (Φ : FieldTheory T I X g) : ∃ Ψ, Ψ ≠ Φ ∧ Nonempty (Φ.Iso Ψ) := by
  let L {S : CSManifold.{0}} (A : Collar.Over I X S) : Hom (.id S) (Φ.obj A) (Φ.obj A) :=
    .ofLinear (fun _ => -LinearMap.id) (fun _ => continuous_neg)
      (fun h x => (map_neg ((Φ.obj A).restrict h) x).symm)
      fun U x => (map_neg ((Φ.obj A).parity U) x).symm
  refine ⟨negative Φ, fun e => ?_, ⟨L, L, fun A U x => neg_neg x, fun A U x => neg_neg x,
    fun φ U x => (map_neg ((Φ.map φ).app U) x).symm,
    fun B U x e => (map_neg ((Φ.act B).app U x) e).symm, fun w U x y => congrArg Neg.neg ?_,
    fun _ _ => rfl⟩⟩
  · let A := emptyOver I X (CSManifold.superDomain 0 0 ⊤)
    have : Nonempty (CSManifold.superDomain 0 0 ⊤).space := ⟨⟨0, trivial⟩⟩
    have h : -Φ.unit A inferInstance = Φ.unit A inferInstance := eq_of_heq
      (congr_arg_heq (fun Θ : FieldTheory T I X g => Θ.unit A inferInstance) e)
    have := IsAddTorsionFree.of_isTorsionFree ℂ ((Φ.obj A).sections ⊤)
    exact unit_ne_zero Φ A inferInstance (neg_eq_self.1 h)
  · show (Φ.union w).app U x y = (Φ.union w).app U (-x) (-y)
    rw [LinearMap.map_neg₂, map_neg, neg_neg]

/-- On the pullback of a collar to another parameter space an isomorphism is determined by its map
on the collar. -/
theorem iso_map (e e' : Φ.Iso Ψ) {f : CSManifold.Hom S' S} {A' : Collar.Over I X S'}
    {A : Collar.Over I X S} (φ : Bordism.Over.Map f (.refl A') (.refl A))
    (h : e.hom A = e'.hom A) : e.hom A' = e'.hom A' :=
  (Φ.isPullback_map φ _ ((Ψ.map φ).precomp (e.hom A))).unique (e.hom_map φ)
    fun U x => (e'.hom_map φ U x).trans (by rw [← h]; rfl)

/-- On a disjoint union of collars an isomorphism is determined by its maps on the two parts. -/
theorem iso_union (e e' : Φ.Iso Ψ) {A C D : Collar.Over I X S}
    (w : Bordism.Over.Union (.refl A) (.refl C) (.refl D)) (hA : e.hom A = e'.hom A)
    (hC : e.hom C = e'.hom C) : e.hom D = e'.hom D :=
  (Φ.isTensor_union w _ ((Ψ.union w).precomp (e.hom A) (e.hom C))).unique (e.hom_union w)
    fun U x y => (e'.hom_union w U x y).trans (by rw [← hA, ← hC]; rfl)

end Iso

section Labels

/-- The field theory of the label `i` has the value one at the labelling of the components by `i`
and zero at that by another label. -/
theorem value_labelTheory {F : Type} [Finite F] [DecidableEq F] (i j : F)
    {A₀ A₁ : Collar.Over 𝓘(ℝ) ℝ S} (B : Bordism.Over A₀ A₁) (h₀ : IsEmpty A₀.1.core.space)
    (h₁ : IsEmpty A₁.1.core.space) (h : ∀ s, ∃ x : B.core, B.surface.proj x = s) :
    IsValue (labelTheory i (.const () : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, Unit), Unit⟯)) B h₀ h₁
      (FiniteCovering.delta (B.toBordism.constLabels j ⊤)) (if i = j then 1 else 0) := by
  refine congrArg (· * (1 : S.functions ⊤)) ((B.toBordism.evalLabel_delta i h j).trans ?_)
  by_cases e : i = j
  · rw [truthValue_of e, if_pos e]
  · rw [truthValue_of_not e, if_neg e]
    rfl

/-- Twists can have many field theories: for a twist of `n` labels, of the type of Segal's modular
functors, there are `n` field theories whose values at every family of nonempty closed surfaces are
linearly independent. -/
theorem exists_twisted (n : ℕ) : ∃ (T : Twist.{0} 𝓘(ℝ, Unit) Unit)
    (Φ : Fin n → FieldTheory T 𝓘(ℝ) ℝ), ∀ {S : CSManifold.{0}} {A₀ A₁ : Collar.Over 𝓘(ℝ) ℝ S}
      (B : Bordism.Over A₀ A₁) (h₀ : IsEmpty A₀.1.core.space) (h₁ : IsEmpty A₁.1.core.space),
      (∀ s, ∃ x : B.core, B.surface.proj x = s) →
        ∃ e : Fin n → ((T.pullback _).obj B).sections ⊤, ∀ i j,
          IsValue (Φ i) B h₀ h₁ (e j) (if i = j then 1 else 0) :=
  ⟨labelTwist (Fin n) _ _, fun i => labelTheory i _, fun B h₀ h₁ h =>
    ⟨_, fun i j => value_labelTheory i j B h₀ h₁ h⟩⟩

/-- Two field theories differ at most in the action of the twist. -/
def AgreeOnCollars (Φ Ψ : FieldTheory T I X g) : Prop :=
  @Φ.obj = @Ψ.obj ∧ HEq @Φ.map @Ψ.map ∧ HEq @Φ.union @Ψ.union ∧ HEq @Φ.unit @Ψ.unit

/-- Field theories that differ only in the action of the twist need not be isomorphic. -/
theorem exists_isEmpty_iso : ∃ (T : Twist.{0} 𝓘(ℝ, Unit) Unit) (Φ Ψ : FieldTheory T 𝓘(ℝ) ℝ),
    AgreeOnCollars Φ Ψ ∧ IsEmpty (Φ.Iso Ψ) := by
  refine ⟨labelTwist Bool _ _, labelTheory true _, labelTheory false _, ⟨rfl, .rfl, .rfl, .rfl⟩,
    ⟨fun e => ?_⟩⟩
  let M := SuperTorus.periodicTorus (w := Complex.I) (by simp) (p := 0) 0 ⊤
  have hM : IsProperMap M.proj := SuperTorus.isProperMap_proj _ _ _
  let B := closedOver M hM (.const _ 𝓘(ℝ) (0 : ℝ))
  have h : ∀ s, ∃ x : B.core, B.surface.proj x = s := fun s =>
    ⟨⟨((s, 0) : SuperTorus.Points ⊤), (core_closedBordism M hM).superset trivial⟩,
      SuperTorus.proj_apply _ _ _ _⟩
  have e := (existsUnique_value _ _ _ _ _).unique
    (iso_value e (value_labelTheory true true B inferInstance inferInstance h))
    (value_labelTheory false true B inferInstance inferInstance h)
  have := nontrivial_functions (S := CSManifold.superDomain 0 0 ⊤) (U := ⊤) (x := ⟨0, trivial⟩)
    trivial
  exact one_ne_zero e

end Labels

section Tensor

variable {T T' P : Twist.{0} I X} {m : T.Product T' P} {Φ : FieldTheory T I X ContMDiffMap.id}
  {Ψ : FieldTheory T' I X ContMDiffMap.id} {Θ Θ' : FieldTheory P I X ContMDiffMap.id}

/-- The tensor product of a theory twisted by `T` and one twisted by `T'` is unique up to
isomorphism. -/
theorem tensor_unique (h : FieldTheory.TensorProduct m Φ Ψ Θ)
    (h' : FieldTheory.TensorProduct m Φ Ψ Θ') : Nonempty (Θ.Iso Θ') :=
  h.nonempty_iso h'

/-- The values of a tensor product are the products of the values. -/
theorem value_tensor (h : FieldTheory.TensorProduct m Φ Ψ Θ) {A₀ A₁ : Collar.Over I X S}
    {B : Bordism.Over A₀ A₁} {h₀ : IsEmpty A₀.1.core.space} {h₁ : IsEmpty A₁.1.core.space}
    {x : (T.obj B).sections ⊤} {y : (T'.obj B).sections ⊤} {r s : S.functions ⊤}
    (hr : IsValue Φ B h₀ h₁ x r) (hs : IsValue Ψ B h₀ h₁ y s) :
    IsValue Θ B h₀ h₁ ((m.mul B).app ⊤ x y) (r * s) := by
  refine (congrArg _ (h.mul_unit A₀ h₀).symm).trans ?_
  refine (h.act_mul_of_even B x y (Φ.parity_unit A₀ h₀) _).trans ?_
  rw [hr, hs, (h.mul A₁).app_smul_left, (h.mul A₁).app_smul_right (Φ.parity_unit A₁ h₁), h.mul_unit,
    smul_smul]

/-- The constant theory is a unit for the tensor product. -/
theorem tensor_constant (Φ : FieldTheory T I X ContMDiffMap.id) :
    Nonempty (FieldTheory.TensorProduct (constantProduct T) (constantTheory _) Φ Φ) :=
  ⟨Φ.constantTensor⟩

/-- The tensor product of the theories of two labels is the theory of their pair. -/
theorem tensor_label {F F' : Type} [Finite F] [Finite F'] (i : F) (j : F') :
    Nonempty (FieldTheory.TensorProduct (labelProduct F F' I X) (labelTheory i ContMDiffMap.id)
      (labelTheory j ContMDiffMap.id) (labelTheory (i, j) ContMDiffMap.id)) :=
  ⟨labelTensor i j _⟩

end Tensor

section Pullback

variable {L : ModelWithCorners ℝ E H} [L.Boundaryless] {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold L ∞ W] [T2Space W] [SecondCountableTopology W]

/-- Pullback along the identity changes nothing. -/
theorem pullback_id : Φ.pullback (ContMDiffMap.id : C^∞⟮I, X; I, X⟯) = Φ :=
  rfl

/-- Pullbacks compose. -/
theorem pullback_comp (h : C^∞⟮J, Y; I, X⟯) (k : C^∞⟮L, W; J, Y⟯) :
    (Φ.pullback h).pullback k = Φ.pullback (h.comp k) :=
  rfl

/-- The pullback functor of the identity is the identity. -/
theorem pullbackFunctor_id : FieldTheory.pullbackFunctor (T := T) (g := g)
    (ContMDiffMap.id : C^∞⟮I, X; I, X⟯) = 𝟭 (FieldTheory T I X g) :=
  rfl

/-- The pullback functors of smooth maps compose. -/
theorem pullbackFunctor_comp (h : C^∞⟮J, Y; I, X⟯) (k : C^∞⟮L, W; J, Y⟯) :
    FieldTheory.pullbackFunctor (T := T) (g := g) h ⋙ FieldTheory.pullbackFunctor k =
      FieldTheory.pullbackFunctor (h.comp k) :=
  rfl

/-- On the untwisted field theories the pullback functor is the composition with the map of
bordisms that `h` induces: at a bordism `B` over `Y` the pullback of a theory has the linear map of
`B` as a bordism over `X`. -/
theorem pullbackFunctor_untwisted (h : C^∞⟮J, Y; I, X⟯)
    (Φ : FieldTheory (constantTwist.{0} K Z) I X g) {A A' : Collar.Over J Y S}
    (B : Bordism.Over A A') :
    ((untwistFunctor _).obj ((FieldTheory.pullbackFunctor h).obj Φ)).hom B =
      ((untwistFunctor g).obj Φ).hom (B.push h) :=
  rfl

/-- On the isomorphisms of untwisted field theories the pullback functor is the composition with the
map of bordisms too: at a collar `A` over `Y` it gives the isomorphism at `A` as a collar over
`X`. -/
theorem pullbackFunctor_untwisted_map (h : C^∞⟮J, Y; I, X⟯)
    {Φ Ψ : FieldTheory (constantTwist.{0} K Z) I X g} (e : Φ ⟶ Ψ) (A : Collar.Over J Y S) :
    ((untwistFunctor _).map ((FieldTheory.pullbackFunctor h).map e)).hom A =
      ((untwistFunctor g).map e).hom (A.push h) :=
  rfl

/-- The pullback of the constant theory is constant. -/
theorem pullback_constant (h : C^∞⟮J, Y; I, X⟯) :
    (constantTheory.{0} g).pullback h = constantTheory (g.comp h) :=
  rfl

/-- For a closed and open part `P` of a manifold there is a field theory with value one at nonempty
closed surfaces in `P` and zero at those outside.  So the value of its pullback at surfaces that are
mapped to a point `w` depends on the image of `w`. -/
theorem exists_pullback (P : Clopens X) :
    ∃ Φ : FieldTheory (constantTwist.{0} 𝓘(ℝ, Unit) Unit) I X, ∀ (h : C^∞⟮L, W; I, X⟯) (w : W)
      {S : CSManifold.{0}} {A : Collar.Over L W S} (hA : IsEmpty A.1.core.space)
      (B : Bordism.Over A A), B.toTarget = .const _ L w →
      (∀ s, ∃ x : B.core, B.surface.proj x = s) →
        (h w ∈ P → IsValue (Φ.pullback h) B hA hA (1 : S.functions ⊤) 1) ∧
          (h w ∉ P → IsValue (Φ.pullback h) B hA hA (1 : S.functions ⊤) 0) := by
  let Φ := constantTheory.{0} (.const () : C^∞⟮I, X; 𝓘(ℝ, Unit), Unit⟯)
  refine ⟨Φ.onPart P, fun h w S _ hA B hB hs => ?_⟩
  have hB' : (B.push h).toTarget = .const _ I (h w) :=
    congrArg (CSManifold.SmoothMap.push · h) hB
  have key {r : S.functions ⊤} (hr : indicator ((B.push h).within P) ⊤ = r) :
      IsValue ((Φ.onPart P).pullback h) B hA hA (1 : S.functions ⊤) r :=
    Subtype.ext (congrArg₂ (· * ·) hr (one_mul (1 : S.functions ⊤)))
  refine ⟨fun hw => key (indicator_of_le
    (le_top.trans (Bordism.Over.within_eq_top hB' hw).ge)), fun hw => key ?_⟩
  rw [Bordism.Over.within_eq_bot hB' hw hs, indicator_of_le_compl (K := ⊥) fun _ _ h => h]

/-- The pullback functor depends on the smooth map: for a closed and open part `P` of a manifold
there is a field theory whose pullbacks along two maps are not isomorphic if one of them sends a
point into `P` and the other sends it out of `P`. -/
theorem exists_isEmpty_hom_pullbackFunctor (P : Clopens X) :
    ∃ Φ : FieldTheory (constantTwist.{0} 𝓘(ℝ, Unit) Unit) I X, ∀ (h k : C^∞⟮L, W; I, X⟯) (w : W),
      h w ∈ P → k w ∉ P → IsEmpty
        ((FieldTheory.pullbackFunctor h).obj Φ ⟶ (FieldTheory.pullbackFunctor k).obj Φ) := by
  obtain ⟨Φ, hΦ⟩ := exists_pullback (I := I) (L := L) (W := W) P
  refine ⟨Φ, fun h k w hw hk => ⟨fun e => ?_⟩⟩
  let M := SuperTorus.periodicTorus (w := Complex.I) (by simp) (p := 0) 0 ⊤
  have hM : IsProperMap M.proj := SuperTorus.isProperMap_proj _ _ _
  let B := closedOver M hM (.const _ L w)
  have hs : ∀ s, ∃ x : B.core, B.surface.proj x = s := fun s =>
    ⟨⟨((s, 0) : SuperTorus.Points ⊤), (core_closedBordism M hM).superset trivial⟩,
      SuperTorus.proj_apply _ _ _ _⟩
  have := nontrivial_functions (S := CSManifold.superDomain 0 0 ⊤) (U := ⊤) (x := ⟨0, trivial⟩)
    trivial
  exact one_ne_zero ((existsUnique_value _ _ _ _ _).unique
    (iso_value e ((hΦ h w inferInstance B rfl hs).1 hw)) ((hΦ k w inferInstance B rfl hs).2 hk))

/-- The pullback of a twist along the identity is the twist. -/
theorem twist_pullback_id : T.pullback (ContMDiffMap.id : C^∞⟮K, Z; K, Z⟯) = T :=
  rfl

/-- Pullbacks of twists compose. -/
theorem twist_pullback_comp (h : C^∞⟮J, Y; I, X⟯) :
    (T.pullback g).pullback h = T.pullback (g.comp h) :=
  rfl

/-- A field theory over `X` twisted by `T` as one twisted by the pullback of `T` to `X`. -/
def overSource (Φ : FieldTheory T I X g) : FieldTheory (T.pullback g) I X ContMDiffMap.id :=
  {Φ with}

/-- The field theories over `X` twisted by `T` are those twisted by the pullback of `T` to `X`. -/
theorem bijective_overSource : Function.Bijective (overSource (T := T) (g := g)) :=
  Function.bijective_iff_has_inverse.2 ⟨fun Φ => {Φ with}, fun _ => rfl, fun _ => rfl⟩

/-- For a closed and open part `P` of a manifold there is a twist that is zero at the nonempty
surfaces outside `P`.  So its pullback at surfaces that are mapped to a point `w` depends on the
image of `w`. -/
theorem exists_twist_pullback (P : Clopens X) :
    ∃ T : Twist.{0} I X, ∀ (h : C^∞⟮L, W; I, X⟯) (w : W) {S : CSManifold.{0}} [Nonempty S.space]
      {A₀ A₁ : Collar.Over L W S} (B : Bordism.Over A₀ A₁), B.toTarget = .const _ L w →
      (∀ s, ∃ x : B.core, B.surface.proj x = s) →
        (Subsingleton (((T.pullback h).obj B).sections ⊤) ↔ h w ∉ P) := by
  refine ⟨partTwist I P, fun h w S _ _ _ B hB hs => ?_⟩
  have hB' : (B.push h).toTarget = .const _ I (h w) :=
    congrArg (CSManifold.SmoothMap.push · h) hB
  refine ⟨fun k hw => ?_, fun hw =>
    subsingleton_cutFunctions (Bordism.Over.within_eq_bot hB' hw hs) ⊤⟩
  have := nontrivial_functions (S := S) (U := ⊤) (x := Classical.arbitrary _) trivial
  let := S.functionsTopology ⊤
  exact zero_ne_one ((isFreeOn_cutOne (Bordism.Over.within_eq_top hB' hw) ⊤).injective (k.elim _ _))

/-- Isomorphisms pull back. -/
def isoPullback {Φ Ψ : FieldTheory T I X g} (e : Φ.Iso Ψ) (h : C^∞⟮J, Y; I, X⟯) :
    (Φ.pullback h).Iso (Ψ.pullback h) :=
  (FieldTheory.pullbackFunctor h).map e

end Pullback

section Concordance

variable {T : Twist.{0} 𝓘(ℝ, Unit) Unit} {Φ Ψ : FieldTheory T I X}

/-- The inclusion `x ↦ (x, t)` of a slice of the cylinder. -/
def slice (I : ModelWithCorners ℝ E H) (X : Type) [TopologicalSpace X] [ChartedSpace H X] (t : ℝ) :
    C^∞⟮I, X; I.prod 𝓘(ℝ), X × ℝ⟯ :=
  ⟨fun x => (x, t), contMDiff_id.prodMk contMDiff_const⟩

/-- A map of the cylinder to itself that keeps the first coordinate. -/
def reparametrize (I : ModelWithCorners ℝ E H) (X : Type) [TopologicalSpace X] [ChartedSpace H X]
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) : C^∞⟮I.prod 𝓘(ℝ), X × ℝ; I.prod 𝓘(ℝ), X × ℝ⟯ :=
  ⟨fun p => (p.1, r p.2), contMDiff_fst.prodMk (hr.contMDiff.comp contMDiff_snd)⟩

theorem iso_congr {Θ : FieldTheory T K Z} {r : C^∞⟮J, Y; K, Z⟯} {a : C^∞⟮I, X; K, Z⟯}
    {b : C^∞⟮I, X; J, Y⟯} (h : a = r.comp b) (e : Nonempty ((Θ.pullback a).Iso Φ)) :
    Nonempty (((Θ.pullback r).pullback b).Iso Φ) := by
  subst h
  exact e

/-- Concordance is the relation between the slices of a field theory over the cylinder at the times
one and zero. -/
theorem isConcordant_iff : Φ.IsConcordant Ψ ↔
    ∃ Θ : FieldTheory T (I.prod 𝓘(ℝ)) (X × ℝ), Nonempty ((Θ.pullback (slice I X 1)).Iso Φ) ∧
      Nonempty ((Θ.pullback (slice I X 0)).Iso Ψ) := by
  let late : Opens ℝ := ⟨Ioi 1, isOpen_Ioi⟩
  let early : Opens ℝ := ⟨Iio (-1), isOpen_Iio⟩
  constructor
  · rintro ⟨Θ, ⟨e⟩, ⟨e'⟩⟩
    let j : C^∞⟮I, X; I.prod 𝓘(ℝ), X × late⟯ :=
      ⟨fun x => (x, ⟨2, by show (1 : ℝ) < 2; norm_num⟩), contMDiff_id.prodMk contMDiff_const⟩
    let j' : C^∞⟮I, X; I.prod 𝓘(ℝ), X × early⟯ :=
      ⟨fun x => (x, ⟨-2, by show (-2 : ℝ) < -1; norm_num⟩), contMDiff_id.prodMk contMDiff_const⟩
    have hr : ContDiff ℝ ∞ fun t : ℝ => t * 4 - 2 :=
      (contDiff_id.mul contDiff_const).sub contDiff_const
    have h : (FieldTheory.bandInclusion I X late).comp j =
        (reparametrize I X hr).comp (slice I X 1) :=
      ContMDiffMap.ext fun x => Prod.ext rfl (show 2 = (1 : ℝ) * 4 - 2 by norm_num)
    have h' : (FieldTheory.bandInclusion I X early).comp j' =
        (reparametrize I X hr).comp (slice I X 0) :=
      ContMDiffMap.ext fun x => Prod.ext rfl (show -2 = (0 : ℝ) * 4 - 2 by norm_num)
    exact ⟨Θ.pullback (reparametrize I X hr), iso_congr h ⟨isoPullback e j⟩,
      iso_congr h' ⟨isoPullback e' j'⟩⟩
  · rintro ⟨Θ, ⟨e⟩, ⟨e'⟩⟩
    have hr : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t + 1) / 2) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
    have h : (slice I X 1).comp (FieldTheory.bandProjection I X late) =
        (reparametrize I X hr).comp (FieldTheory.bandInclusion I X late) :=
      ContMDiffMap.ext fun p => Prod.ext rfl (Real.smoothTransition.one_of_one_le (by
        have := Set.mem_Ioi.1 p.2.2
        show 1 ≤ (p.2.1 + 1) / 2
        linarith)).symm
    have h' : (slice I X 0).comp (FieldTheory.bandProjection I X early) =
        (reparametrize I X hr).comp (FieldTheory.bandInclusion I X early) :=
      ContMDiffMap.ext fun p => Prod.ext rfl (Real.smoothTransition.zero_of_nonpos (by
        have := Set.mem_Iio.1 p.2.2
        show (p.2.1 + 1) / 2 ≤ 0
        linarith)).symm
    exact ⟨Θ.pullback (reparametrize I X hr), iso_congr h ⟨isoPullback e _⟩,
      iso_congr h' ⟨isoPullback e' _⟩⟩

/-- Isomorphic field theories are concordant. -/
theorem isConcordant_of_iso (e : Φ.Iso Ψ) : Φ.IsConcordant Ψ :=
  isConcordant_iff.2 ⟨Φ.pullback ⟨Prod.fst, contMDiff_fst⟩, iso_refl Φ, ⟨e⟩⟩

/-- The slices of a field theory over the cylinder at any two times are concordant. -/
theorem isConcordant_slices (Θ : FieldTheory T (I.prod 𝓘(ℝ)) (X × ℝ)) (a b : ℝ) :
    (Θ.pullback (slice I X a)).IsConcordant (Θ.pullback (slice I X b)) := by
  have hr : ContDiff ℝ ∞ fun t : ℝ => b + t * (a - b) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  have h : slice I X a = (reparametrize I X hr).comp (slice I X 1) :=
    ContMDiffMap.ext fun x => Prod.ext rfl (show a = b + (1 : ℝ) * (a - b) by ring)
  have h' : slice I X b = (reparametrize I X hr).comp (slice I X 0) :=
    ContMDiffMap.ext fun x => Prod.ext rfl (show b = b + (0 : ℝ) * (a - b) by ring)
  exact isConcordant_iff.2 ⟨Θ.pullback (reparametrize I X hr), iso_congr h (iso_refl _),
    iso_congr h' (iso_refl _)⟩

/-- Concordance is symmetric. -/
theorem isConcordant_symm (h : Φ.IsConcordant Ψ) : Ψ.IsConcordant Φ := by
  obtain ⟨Θ, e, e'⟩ := isConcordant_iff.1 h
  have hr : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  have k : slice I X 0 = (reparametrize I X hr).comp (slice I X 1) :=
    ContMDiffMap.ext fun x => Prod.ext rfl (sub_self (1 : ℝ)).symm
  have k' : slice I X 1 = (reparametrize I X hr).comp (slice I X 0) :=
    ContMDiffMap.ext fun x => Prod.ext rfl (sub_zero (1 : ℝ)).symm
  exact isConcordant_iff.2 ⟨Θ.pullback (reparametrize I X hr), iso_congr k e', iso_congr k' e⟩

/-- Concordant field theories pull back to concordant ones. -/
theorem isConcordant_pullback (h : Φ.IsConcordant Ψ) (g : C^∞⟮J, Y; I, X⟯) :
    (Φ.pullback g).IsConcordant (Ψ.pullback g) := by
  obtain ⟨Θ, ⟨e⟩, ⟨e'⟩⟩ := isConcordant_iff.1 h
  exact isConcordant_iff.2 ⟨Θ.pullback ⟨fun p : Y × ℝ => (g p.1, p.2),
    (g.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd⟩, ⟨isoPullback e g⟩, ⟨isoPullback e' g⟩⟩

end Concordance

/-- Concordant field theories of the constant twist have the same value at a torus with periodic
spin structure and a constant map to the target. -/
theorem isConcordant_value {Φ Ψ : FieldTheory (constantTwist.{0} 𝓘(ℝ, Unit) Unit) I X}
    (h : Φ.IsConcordant Ψ) {w : ℂ} (hw : 0 < w.im) (x : X)
    {r r' : (CSManifold.superDomain 0 0 ⊤).functions ⊤} :
    let B := closedOver (SuperTorus.periodicTorus hw 0 ⊤) (SuperTorus.isProperMap_proj _ _ _)
      (.const _ I x)
    IsValue Φ B inferInstance inferInstance (1 : (CSManifold.superDomain 0 0 ⊤).functions ⊤) r →
      IsValue Ψ B inferInstance inferInstance (1 : (CSManifold.superDomain 0 0 ⊤).functions ⊤) r' →
        r = r' :=
  SuperTorus.eq_of_isConcordant hw h x

/-- Not all field theories are concordant.  The value at a torus is one for the constant theory, and
zero for a theory that vanishes on nonempty surfaces. -/
theorem exists_not_isConcordant :
    ∃ Φ Ψ : FieldTheory (constantTwist.{0} 𝓘(ℝ, Unit) Unit) 𝓘(ℝ) ℝ, ¬Φ.IsConcordant Ψ := by
  let S := CSManifold.superDomain 0 0 ⊤
  obtain ⟨Ψ, hΨ⟩ := exists_pullback (I := 𝓘(ℝ)) (L := 𝓘(ℝ)) (W := ℝ) (⊥ : Clopens ℝ)
  refine ⟨constantTheory _, Ψ, fun h => ?_⟩
  let M := SuperTorus.periodicTorus (w := Complex.I) (by simp) (p := 0) 0 ⊤
  have hM : IsProperMap M.proj := SuperTorus.isProperMap_proj _ _ _
  let B := closedOver M hM (.const _ 𝓘(ℝ) (0 : ℝ))
  have hs : ∀ s, ∃ x : B.core, B.surface.proj x = s := fun s =>
    ⟨⟨((s, 0) : SuperTorus.Points ⊤), (core_closedBordism M hM).superset trivial⟩,
      SuperTorus.proj_apply _ _ _ _⟩
  have := nontrivial_functions (S := S) (U := ⊤) (x := ⟨0, trivial⟩) trivial
  exact one_ne_zero (isConcordant_value h _ 0 (r := 1) rfl
    ((hΨ ContMDiffMap.id 0 inferInstance B rfl hs).2 id))

end FieldTheorySanity

end FurtherTheory

end
