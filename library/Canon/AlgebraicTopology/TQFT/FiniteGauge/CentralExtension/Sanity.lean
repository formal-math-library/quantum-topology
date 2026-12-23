/-
Tests for central extensions of groupoids and for the extension of unit vectors of a multiplicative
line bundle.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge.CentralExtension
import Canon.Lemmas.FiniteGauge.CocycleLineBundle
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for `CategoryTheory.Functor.GroupoidCentralExtension` and `unitExtension`

A central extension `c` of a groupoid by `A` along `j : Ĝ ⥤ G` is recorded through the central
automorphisms `c.act X z`; the action of `z` on a morphism `a` out of `X` is `c.act X z ≫ a`.

* this is an action of `A` on every morphism set, it preserves the fibres of `j`, every fibre is
  an `A`-torsor, and `(z • a) ≫ (w • b) = (z w) • (a ≫ b)`; `j` is a bijection on objects and full;
* conversely such an action on the morphism sets of `Ĝ` comes from exactly this structure;
* `j` is faithful exactly when `A` is trivial, so an identity functor is not a central extension by
  a nontrivial group; every vertex group of `Ĝ` is a central extension of groups;
* four small functors that fail one law each: the identity of the one-object groupoid of `ℤ/2`
  (no free action over identities), its functor to the point (fibres too large for the trivial
  group), the inclusion of a point among two (not surjective on objects) and the functor from two
  isolated points to two joined points (not full);
* the unit vectors of a multiplicative line bundle: the fibre over `f` is the unit sphere of `L_f`,
  the circle acts by scalar multiplication, composition is the gluing; for the bundle of a cocycle
  `c` the morphisms are the pairs `(f, z)` with `(f, z) ≫ (g, w) = (f ≫ g, c (f, g) z w)`; for the
  trivial bundle they compose componentwise, for the Pauli lines over `ℤ/2 × ℤ/2` acting on itself
  by conjugation the lifts of `(1, 0)` and `(0, 1)` anticommute at every object.
-/

namespace GroupoidCentralExtensionSanity

open CategoryTheory

universe u₁ u₂ v₁ v₂ w

section General

variable {E : Type u₁} {N : Type u₂} [Groupoid.{v₁} E] [Groupoid.{v₂} N] {A : Type w} [CommGroup A]
  {j : E ⥤ N} (c : j.GroupoidCentralExtension A)

/-- The action of `A` preserves the fibres of `j`. -/
theorem map_act_comp {X Y : E} (z : A) (a : X ⟶ Y) : j.map (c.act X z ≫ a) = j.map a := by
  rw [j.map_comp, c.map_act, Category.id_comp]

/-- The unit of `A` acts trivially. -/
theorem act_one_comp {X Y : E} (a : X ⟶ Y) : c.act X 1 ≫ a = a := by
  rw [map_one]
  exact Category.id_comp a

/-- The action of a product is the composite of the actions. -/
theorem act_mul_comp {X Y : E} (z w : A) (a : X ⟶ Y) :
    c.act X (z * w) ≫ a = c.act X z ≫ c.act X w ≫ a := by
  rw [map_mul]
  exact Category.assoc _ _ _

/-- The action of `A` on a morphism set is free. -/
theorem act_comp_injective {X Y : E} (a : X ⟶ Y) : Function.Injective fun z : A => c.act X z ≫ a := by
  intro z w h
  have h' : c.act X (z * w⁻¹) ≫ c.act X w ≫ a = c.act X w ≫ a := by
    rw [← act_mul_comp, inv_mul_cancel_right]
    exact h
  exact mul_inv_eq_one.1 (c.act_comp_eq _ _ h')

/-- Condition (i): the fibre of `j` through `a` is an `A`-torsor, that is `z ↦ z • a` is a bijection
from `A` onto it. -/
theorem bijective_act_comp {X Y : E} (a : X ⟶ Y) :
    Function.Bijective fun z : A =>
      (⟨c.act X z ≫ a, map_act_comp c z a⟩ : {b : X ⟶ Y // j.map b = j.map a}) := by
  refine ⟨fun z w h => act_comp_injective c a (congrArg Subtype.val h), fun b => ?_⟩
  obtain ⟨z, hz⟩ := c.exists_act a b.1 b.2.symm
  exact ⟨z, Subtype.ext hz.symm⟩

/-- Condition (ii): the action is compatible with composition, `(z • a) ≫ (w • b) = (z w) • (a ≫ b)`. -/
theorem act_comp_act_comp {X Y Z : E} (z w : A) (a : X ⟶ Y) (b : Y ⟶ Z) :
    (c.act X z ≫ a) ≫ c.act Y w ≫ b = c.act X (z * w) ≫ a ≫ b := by
  rw [act_mul_comp, Category.assoc, ← Category.assoc a, ← c.act_comm w a, Category.assoc]

/-- The objects of `Ĝ` are those of `G`: every object of `G` is the image of exactly one object. -/
theorem existsUnique_obj (c : j.GroupoidCentralExtension A) (Y : N) : ∃! X : E, j.obj X = Y :=
  c.bijective_obj.existsUnique Y

/-- The functor `j` is surjective on morphisms: every morphism between two images lifts. -/
theorem exists_map_eq (c : j.GroupoidCentralExtension A) {X Y : E} (g : j.obj X ⟶ j.obj Y) :
    ∃ a : X ⟶ Y, j.map a = g :=
  c.map_surjective g

/-- The functor of a central extension is faithful exactly when the group is trivial. -/
theorem faithful_iff (c : j.GroupoidCentralExtension A) [Nonempty E] :
    j.Faithful ↔ Subsingleton A := by
  constructor
  · intro hj
    obtain ⟨X⟩ := ‹Nonempty E›
    refine ⟨fun z w => ?_⟩
    have h : ∀ z : A, z = 1 := fun z => by
      have h1 : c.act X z = 𝟙 X := j.map_injective ((c.map_act X z).trans (j.map_id X).symm)
      exact c.act_comp_eq z (𝟙 X) (by rw [h1, Category.id_comp])
    rw [h z, h w]
  · intro hA
    refine ⟨fun {X Y} a b h => ?_⟩
    obtain ⟨z, hz⟩ := c.exists_act a b h
    rw [hz, Subsingleton.elim z 1, act_one_comp]

/-- The vertex group of `Ĝ` at `X` as an extension of the vertex group of `G` at `j X` by
`A`, the kernel being the central automorphisms `c.act X z`. -/
def vertexExtension (X : E) : GroupExtension A (X ⟶ X) (j.obj X ⟶ j.obj X) where
  inl := c.act X
  rightHom := ⟨⟨j.map, j.map_id X⟩, fun f g => j.map_comp f g⟩
  inl_injective z z' h := by
    have h' : c.act X (z * z'⁻¹) ≫ c.act X z' = c.act X z' :=
      ((map_mul (c.act X) _ _).symm.trans (by rw [inv_mul_cancel_right])).trans h
    exact mul_inv_eq_one.1 (c.act_comp_eq _ _ h')
  range_inl_eq_ker_rightHom := by
    ext f
    constructor
    · rintro ⟨z, rfl⟩
      exact MonoidHom.mem_ker.2 (c.map_act X z)
    · intro hf
      obtain ⟨z, hz⟩ := c.exists_act (𝟙 X) f ((j.map_id X).trans (MonoidHom.mem_ker.1 hf).symm)
      exact ⟨z, (hz.trans (Category.comp_id _)).symm⟩
  rightHom_surjective g := c.map_surjective g

/-- Each vertex group of `Ĝ` is a central extension of the vertex group of `G` by `A`, in the sense
of `GroupExtension`. -/
theorem vertexExtension_isCentral (X : E) : (vertexExtension c X).IsCentral := by
  rintro _ ⟨z, rfl⟩
  exact Subgroup.mem_center_iff.2 fun f => (c.act_comm z f).symm

end General

section Converse

variable {E : Type u₁} {N : Type u₂} [Groupoid.{v₁} E] [Groupoid.{v₂} N] {A : Type w} [CommGroup A]

/-- The printed definition gives the structure: a functor which is bijective on objects and
surjective on morphisms, with an action of `A` on every morphism set of `Ĝ` which preserves the
fibres, is free and transitive on them, and satisfies `(z • a) ≫ (w • b) = (z w) • (a ≫ b)`, is a
central extension whose action is the given one. -/
theorem exists_of_action (j : E ⥤ N) (hobj : Function.Bijective j.obj)
    (hmap : ∀ {X Y : E}, Function.Surjective (j.map : (X ⟶ Y) → _))
    (smul : ∀ {X Y : E}, A → (X ⟶ Y) → (X ⟶ Y))
    (one_smul : ∀ {X Y : E} (a : X ⟶ Y), smul 1 a = a)
    (map_smul : ∀ {X Y : E} (z : A) (a : X ⟶ Y), j.map (smul z a) = j.map a)
    (free : ∀ {X Y : E} (z : A) (a : X ⟶ Y), smul z a = a → z = 1)
    (transitive : ∀ {X Y : E} (a b : X ⟶ Y), j.map a = j.map b → ∃ z, b = smul z a)
    (smul_comp : ∀ {X Y Z : E} (z w : A) (a : X ⟶ Y) (b : Y ⟶ Z),
      smul z a ≫ smul w b = smul (z * w) (a ≫ b)) :
    ∃ c : j.GroupoidCentralExtension A, ∀ {X Y : E} (z : A) (a : X ⟶ Y),
      c.act X z ≫ a = smul z a := by
  have key : ∀ {X Y : E} (z : A) (a : X ⟶ Y), smul z (𝟙 X) ≫ a = smul z a := fun {X Y} z a => by
    have h := smul_comp z 1 (𝟙 X) a
    rwa [one_smul, mul_one, Category.id_comp] at h
  have key' : ∀ {X Y : E} (z : A) (a : X ⟶ Y), a ≫ smul z (𝟙 Y) = smul z a := fun {X Y} z a => by
    have h := smul_comp 1 z a (𝟙 Y)
    rwa [one_smul, one_mul, Category.comp_id] at h
  refine ⟨{ act := fun X =>
              { toFun := fun z => smul z (𝟙 X)
                map_one' := one_smul _
                map_mul' := fun z w => by
                  have h := smul_comp z w (𝟙 X) (𝟙 X)
                  rw [Category.id_comp] at h
                  exact h.symm }
            act_comm := fun z f => (key z f).trans (key' z f).symm
            map_act := fun X z => (map_smul z (𝟙 X)).trans (j.map_id X)
            bijective_obj := hobj
            map_surjective := hmap
            exists_act := fun f g h => by
              obtain ⟨z, hz⟩ := transitive f g h
              exact ⟨z, hz.trans (key z f).symm⟩
            act_comp_eq := fun z f h => free z f ((key z f).symm.trans h) }, fun z a => key z a⟩

end Converse

section NonExample

/-- Non-example: the identity functor of a nonempty groupoid is not a central extension by a
nontrivial group, the fibres being points. -/
theorem not_nonempty_id (N : Type u₂) [Groupoid.{v₂} N] [Nonempty N] (A : Type w) [CommGroup A]
    [Nontrivial A] : ¬ Nonempty ((𝟭 N).GroupoidCentralExtension A) := by
  rintro ⟨c⟩
  exact not_subsingleton A ((faithful_iff c).1 inferInstance)

/-- Non-example: the identity functor of the one-object groupoid of `ℤ/2` is not a central
extension by `ℤ/2`: the group would act by morphisms over identities, hence trivially, and a
trivial action of a nontrivial group is not free. -/
theorem isEmpty_id_singleObj :
    IsEmpty ((𝟭 (SingleObj (Multiplicative (ZMod 2)))).GroupoidCentralExtension
      (Multiplicative (ZMod 2))) := by
  refine ⟨fun c => ?_⟩
  have h1 : c.act (SingleObj.star _) (Multiplicative.ofAdd 1) = 𝟙 _ :=
    c.map_act (SingleObj.star _) (Multiplicative.ofAdd 1)
  have h2 := c.act_comp_eq (Multiplicative.ofAdd 1) (𝟙 (SingleObj.star _))
    (by rw [h1, Category.id_comp])
  exact absurd h2 (by decide)

/-- Non-example: the functor from the one-object groupoid of `ℤ/2` to the point is not a central
extension by the trivial group: the fibre over the identity has two elements, and the trivial
group is not transitive on it. -/
theorem isEmpty_mapHom_one :
    IsEmpty
      ((SingleObj.mapHom (Multiplicative (ZMod 2)) Unit 1).GroupoidCentralExtension Unit) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨z, hz⟩ := c.exists_act (X := SingleObj.star _) (Y := SingleObj.star _)
    (Multiplicative.ofAdd (1 : ZMod 2)) (1 : Multiplicative (ZMod 2)) rfl
  rw [Subsingleton.elim z 1, map_one] at hz
  have h3 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) :=
    hz.trans (Category.id_comp _)
  exact absurd h3 (by decide)

/-- Non-example: the inclusion of a point into the discrete groupoid on two points is not a
central extension, even by the trivial group: the second point is the image of no object. -/
theorem isEmpty_discrete_inclusion :
    IsEmpty
      ((Discrete.functor fun _ : Unit => Discrete.mk true).GroupoidCentralExtension Unit) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨X, hX⟩ := c.bijective_obj.2 (Discrete.mk false)
  exact Bool.noConfusion (congrArg Discrete.as hX)

/-- Non-example: the functor from the discrete groupoid on two points to the groupoid with two
objects and exactly one morphism between any two of them, the identity on objects, is not a
central extension by the trivial group: it is a bijection on objects and on every vertex group,
but the morphism joining the two objects has no lift. -/
theorem isEmpty_discrete_to_codiscrete :
    IsEmpty ((Discrete.functor
      (C := InducedCategory (SingleObj Unit) fun _ : Bool => SingleObj.star Unit)
      id).GroupoidCentralExtension Unit) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨f, -⟩ := c.map_surjective (X := Discrete.mk false) (Y := Discrete.mk true)
    (InducedCategory.homMk (𝟙 _))
  exact Bool.noConfusion (Discrete.eq_of_hom f)

end NonExample

section UnitVectors

open Groupoid Groupoid.MultiplicativeLineBundle Metric TensorProduct

variable {N : Type u₂} [Groupoid.{v₂} N] (K : Groupoid.MultiplicativeLineBundle.{u₂, v₂, w} N)

/-- The fibre of the projection over a morphism `f` of `G` is the unit sphere of the line `L_f`. -/
theorem bijective_fibre {X Y : UnitVectors K} (f : X.as ⟶ Y.as) :
    Function.Bijective fun u : sphere (0 : K.line f) 1 =>
      (⟨⟨f, u⟩, rfl⟩ : {a : X ⟶ Y // K.proj.map a = f}) := by
  refine ⟨fun u v h => ?_, ?_⟩
  · have h' : (⟨f, u⟩ : Σ g : X.as ⟶ Y.as, sphere (0 : K.line g) 1) = ⟨f, v⟩ :=
      congrArg Subtype.val h
    exact eq_of_heq (Sigma.mk.inj h').2
  · rintro ⟨⟨g, u⟩, rfl⟩
    exact ⟨u, rfl⟩

/-- The composite of two unit vectors is their image under the gluing. -/
theorem comp_snd {X Y Z : UnitVectors K} (a : X ⟶ Y) (b : Y ⟶ Z) :
    ((a ≫ b).2 : K.line (a.1 ≫ b.1)) = K.mul rfl ((a.2 : K.line a.1) ⊗ₜ (b.2 : K.line b.1)) :=
  rfl

/-- The identity of an object is the unit vector of the bundle. -/
theorem id_snd (X : UnitVectors K) : ((𝟙 X : X ⟶ X).2 : K.line (𝟙 X.as)) = K.unit X.as :=
  rfl

/-- The circle acts on the unit vectors by scalar multiplication: `z • (f, u) = (f, z u)`. -/
theorem unitExtension_act_comp {X Y : UnitVectors K} (z : Circle) (a : X ⟶ Y) :
    K.unitExtension.act X z ≫ a = ⟨a.1, circleSmul z a.2⟩ := by
  change (⟨𝟙 X.as, circleSmul z (K.unitVec X.as)⟩ : X ⟶ X) ≫ a = _
  refine Eq.trans ?_
    (congrArg (fun b : X ⟶ Y => (⟨b.1, circleSmul z b.2⟩ : X ⟶ Y)) (Category.id_comp a))
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  exact (congrArg (K.mul _) (smul_tmul' (z : ℂ) _ _).symm).trans (map_smul (K.mul _) _ _)

end UnitVectors

section Cocycle

open Groupoid Groupoid.MultiplicativeLineBundle Metric TensorProduct

variable {N : Type u₂} [Groupoid.{v₂} N] {c : CircleCocycle N}

/-- In the groupoid of unit vectors of the bundle of a cocycle `c`, the morphism `(f, z)`: the
point `z` of the circle, a unit vector of `L_f = ℂ`. -/
def cocycleHom {X Y : UnitVectors (ofCocycle c)} (f : X.as ⟶ Y.as) (z : Circle) : X ⟶ Y :=
  ⟨f, ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩⟩

/-- The morphisms of unit vectors of the bundle of a cocycle are the pairs `(f, z)` of a morphism
of `G` and a point of the circle. -/
theorem bijective_cocycleHom {X Y : UnitVectors (ofCocycle c)} :
    Function.Bijective fun p : (X.as ⟶ Y.as) × Circle => (cocycleHom p.1 p.2 : X ⟶ Y) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun a => (a.1, ⟨@id ℂ a.2.1, show @id ℂ a.2.1 ∈ Submonoid.unitSphere ℂ from a.2.2⟩),
      fun _ => rfl, fun _ => rfl⟩

/-- The pairs compose through the cocycle, `(f, z) ≫ (g, w) = (f ≫ g, c (f, g) z w)`: the unit
vectors of the bundle of `c` are the central extension of `G` by the circle with cocycle `c`. -/
theorem cocycleHom_comp {X Y Z : UnitVectors (ofCocycle c)} (f : X.as ⟶ Y.as) (g : Y.as ⟶ Z.as)
    (z w : Circle) :
    cocycleHom f z ≫ cocycleHom g w = cocycleHom (f ≫ g) (c.1 f g * (z * w)) := by
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  change (c.1 f g : ℂ) * ((z : ℂ) * (w : ℂ)) = ((c.1 f g * (z * w) : Circle) : ℂ)
  rw [Circle.coe_mul, Circle.coe_mul]

/-- The circle acts on the pairs through the second entry: `z • (f, w) = (f, z w)`. -/
theorem act_comp_cocycleHom {X Y : UnitVectors (ofCocycle c)} (f : X.as ⟶ Y.as) (z w : Circle) :
    (ofCocycle c).unitExtension.act X z ≫ cocycleHom f w = cocycleHom f (z * w) := by
  rw [unitExtension_act_comp]
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  change (z : ℂ) * (w : ℂ) = ((z * w : Circle) : ℂ)
  rw [Circle.coe_mul]

/-- Example (the trivial bundle): the morphisms of unit vectors are the pairs `(f, z)`, composed
componentwise; this is the product of `G` with the circle. -/
theorem trivial_comp {X Y Z : UnitVectors (trivial N)} (f : X.as ⟶ Y.as) (g : Y.as ⟶ Z.as)
    (z w : Circle) :
    (cocycleHom f z : X ⟶ Y) ≫ (cocycleHom g w : Y ⟶ Z) = cocycleHom (f ≫ g) (z * w) :=
  (cocycleHom_comp f g z w).trans (congrArg (cocycleHom (f ≫ g)) (one_mul (z * w)))

end Cocycle

section Pauli

open Groupoid Groupoid.MultiplicativeLineBundle Metric TensorProduct

/-- The object `x` of the groupoid of unit vectors of the Pauli lines: an element of
`ℤ/2 × ℤ/2`. -/
def pauliPoint (x : Multiplicative (ZMod 2 × ZMod 2)) : UnitVectors pauli := ⟨(), x⟩

/-- The morphism `⟨x, g⟩ : x ⟶ g x g⁻¹ = x` of the groupoid of `ℤ/2 × ℤ/2` acting on itself by
conjugation. -/
def loop (x g : Multiplicative (ZMod 2 × ZMod 2)) : (pauliPoint x).as ⟶ (pauliPoint x).as :=
  ⟨ConjAct.toConjAct g, by
    change ConjAct.toConjAct g • x = x
    rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, mul_comm, inv_mul_cancel_left]⟩

/-- These morphisms compose by the product of the group. -/
theorem loop_comp (x g₁ g₂ : Multiplicative (ZMod 2 × ZMod 2)) :
    loop x g₁ ≫ loop x g₂ = loop x (g₂ * g₁) :=
  Subtype.ext (ActionCategory.comp_val _ _)

/-- The lift of `⟨x, g⟩` given by the unit vector `1 ∈ ℂ = L⟨x, g⟩`. -/
noncomputable def pauliHom (x g : Multiplicative (ZMod 2 × ZMod 2)) :
    pauliPoint x ⟶ pauliPoint x :=
  cocycleHom (loop x g) 1

/-- Example (the Pauli lines over `ℤ/2 × ℤ/2`): at every object the lifts compose up to the sign
`(-1) ^ (g₁₂ g₂₁)`. -/
theorem pauliHom_comp (x g₁ g₂ : Multiplicative (ZMod 2 × ZMod 2)) :
    pauliHom x g₁ ≫ pauliHom x g₂ =
      pauli.unitExtension.act (pauliPoint x) (signCircle (pauliSign g₁ g₂)) ≫
        pauliHom x (g₂ * g₁) := by
  refine (cocycleHom_comp (loop x g₁) (loop x g₂) 1 1).trans ?_
  refine Eq.trans ?_ (act_comp_cocycleHom (loop x (g₂ * g₁)) _ 1).symm
  exact congrArg₂ cocycleHom (loop_comp x g₁ g₂)
    (show signCircle (pauliSign g₁ g₂) * (1 * 1) = signCircle (pauliSign g₁ g₂) * 1 by
      rw [one_mul])

/-- The lifts of `⟨x, (1, 0)⟩` and `⟨x, (0, 1)⟩` anticommute, as the Pauli matrices do. -/
theorem pauliHom_anticomm (x : Multiplicative (ZMod 2 × ZMod 2)) :
    pauliHom x (Multiplicative.ofAdd (0, 1)) ≫ pauliHom x (Multiplicative.ofAdd (1, 0)) =
      pauli.unitExtension.act (pauliPoint x) (-1) ≫
        pauliHom x (Multiplicative.ofAdd (1, 0)) ≫ pauliHom x (Multiplicative.ofAdd (0, 1)) := by
  rw [pauliHom_comp, pauliHom_comp x (Multiplicative.ofAdd (1, 0)),
    show pauliSign (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) = -1 by decide,
    show pauliSign (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) = 1 by decide,
    signCircle_neg_one, map_one, act_one_comp,
    show (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) * Multiplicative.ofAdd (0, 1)) =
      Multiplicative.ofAdd (0, 1) * Multiplicative.ofAdd (1, 0) from mul_comm _ _]

/-- So every vertex group of this central extension of the groupoid of the abelian group
`ℤ/2 × ℤ/2` by the circle is not abelian. -/
theorem pauliHom_comp_ne (x : Multiplicative (ZMod 2 × ZMod 2)) :
    pauliHom x (Multiplicative.ofAdd (0, 1)) ≫ pauliHom x (Multiplicative.ofAdd (1, 0)) ≠
      pauliHom x (Multiplicative.ofAdd (1, 0)) ≫ pauliHom x (Multiplicative.ofAdd (0, 1)) := by
  rw [pauliHom_anticomm]
  intro h
  have h1 : (-1 : Circle) = 1 := pauli.unitExtension.act_comp_eq _ _ h
  have h2 : (-1 : ℂ) = 1 := by
    have := congrArg (fun z : Circle => (z : ℂ)) h1
    simpa using this
  norm_num at h2

end Pauli

section Section

variable {N E G : Type*} [Group N] [Group E] [Group G] {S : GroupExtension N E G} (σ : S.Section)

/-- The cocycle of a section is `σ (g h) σ(h)⁻¹ σ(g)⁻¹`. -/
theorem inl_centralCocycle (g h : G) :
    S.inl (σ.centralCocycle (g, h)) = σ (g * h) * (σ h)⁻¹ * (σ g)⁻¹ :=
  MonoidHom.apply_ofInjective_symm S.inl_injective _

/-- It is the inverse of the factor set `f` with `σ(g) σ(h) = f (g, h) σ (g h)`. -/
theorem centralCocycle_eq_inv {f : G × G → N}
    (hf : ∀ g h, σ g * σ h = S.inl (f (g, h)) * σ (g * h)) (g h : G) :
    σ.centralCocycle (g, h) = (f (g, h))⁻¹ := by
  apply S.inl_injective
  rw [inl_centralCocycle, map_inv, mul_assoc, ← mul_inv_rev, hf, mul_inv_rev,
    mul_inv_cancel_left]

/-- For a central extension it is a cocycle. -/
theorem centralCocycle_mul (hS : S.IsCentral) (g h k : G) :
    σ.centralCocycle (g * h, k) * σ.centralCocycle (g, h) =
      σ.centralCocycle (g, h * k) * σ.centralCocycle (h, k) := by
  apply S.inl_injective
  have hc := Subgroup.mem_center_iff.1 (hS ⟨σ.centralCocycle (h, k), rfl⟩) (σ g)⁻¹
  rw [inl_centralCocycle] at hc
  rw [map_mul, map_mul, inl_centralCocycle, inl_centralCocycle, inl_centralCocycle,
    inl_centralCocycle, mul_assoc (σ (g * (h * k)) * (σ (h * k))⁻¹), hc, mul_assoc g h k]
  group

end Section

end GroupoidCentralExtensionSanity
