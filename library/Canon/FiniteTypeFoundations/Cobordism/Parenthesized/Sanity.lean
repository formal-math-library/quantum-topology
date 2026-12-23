/-
Tests for the category of Lagrangian q-cobordisms.
-/
import Canon.FiniteTypeFoundations.Cobordism.Parenthesized
import Canon.FiniteTypeFoundations.Cobordism.TensorClass.Sanity
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwistedSum
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorAssoc
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorFunctor
import Mathlib.CategoryTheory.Equivalence

/-!
# Tests for Lagrangian q-cobordisms

The two bracketings of three letters are different objects of the same genus; composition is
stacking and the tensor product juxtaposes words and cobordisms.  Forgetting the bracketing is an
equivalence with `LCob`, under which the associators are identities, so they are natural and satisfy
the pentagon; the cube of the empty word is a unit on the right; the twist of the letter left of
the letter is the twist of the first handle.
-/

noncomputable section

namespace FiniteTypeFoundations.LCobQSanity

open CategoryTheory
open LCobQObj (word)
open LCobQ (tensor)

/-- The object with one letter. -/
def dot : LCobQ :=
  LCobQObj.of (NonAssocWord.of ())

/-- The object of the empty word. -/
def empty : LCobQ :=
  LCobQObj.of 1

/-- The letter has genus `1` and the empty word genus `0`. -/
theorem genus_dot_empty : (word dot).length = 1 ∧ (word empty).length = 0 :=
  ⟨rfl, rfl⟩

/-- `((••)•)` and `(•(••))` are different objects, both of genus `3`. -/
theorem bracketings_ne :
    tensor (tensor dot dot) dot ≠ tensor dot (tensor dot dot) ∧
      (word (tensor (tensor dot dot) dot)).length = 3 ∧
      (word (tensor dot (tensor dot dot))).length = 3 := by
  refine ⟨fun h => ?_, rfl, rfl⟩
  have := congrArg word h
  simp [tensor, word, LCobQObj.of, dot, NonAssocWord.of, ← WithOne.coe_mul] at this
  injection this with h1
  exact absurd h1 (by simp [← FreeMagma.mul_eq])

/-- The product of objects is the product of words, and the empty word is a unit. -/
theorem tensor_word (a b : LCobQ) :
    word (tensor a b) = word a * word b ∧ tensor empty a = a ∧ tensor a empty = a :=
  ⟨rfl, one_mul (word a), mul_one (word a)⟩

/-- A morphism between two words is a class of Lagrangian cobordisms between their genera, so
either bracketing of three letters has an identity cobordism to the other. -/
theorem hom_eq_lagrangianClass (a b : LCobQ) :
    (a ⟶ b) = LagrangianClass (word a).length (word b).length :=
  rfl

/-- The operations of the category are those of Lagrangian classes: every morphism has a
Lagrangian representative, the composite is the composite of classes with the first on top, and
the identity is the product cobordism. -/
theorem category_operations (a b c : LCobQ) (u : LCobQ.category.Hom a b)
    (v : LCobQ.category.Hom b c) :
    (∃ M : Cobordism (word a).length (word b).length,
        CobordismClass.mk M = (u : LagrangianClass (word a).length (word b).length).1 ∧
          M.IsLagrangian) ∧
      LCobQ.category.comp u v = LagrangianClass.comp u v ∧
      (LCobQ.category.id a : LagrangianClass (word a).length (word a).length).1 =
        CobordismClass.mk (Cobordism.identity (word a).length) :=
  ⟨u.2, rfl, rfl⟩

/-- Composition is stacking, the first on top. -/
theorem comp_stack {a b c : LCobQ} {M : Cobordism (word a).length (word b).length}
    {N : Cobordism (word b).length (word c).length}
    {P : Cobordism (word a).length (word c).length}
    (hP : Cobordism.IsComposite M N P) (hM : M.IsLagrangian) (hN : N.IsLagrangian) :
    CategoryStruct.comp (X := a) (Y := b) (Z := c) (LagrangianClass.mk M hM)
        (LagrangianClass.mk N hN) =
      LagrangianClass.mk P (hM.of_isComposite hP hN) :=
  Subtype.ext (CobordismClass.comp_mk hP)

/-- The identity is the product cobordism. -/
theorem id_eq_identity (a : LCobQ) :
    (𝟙 a : LagrangianClass (word a).length (word a).length).1 =
      CobordismClass.mk (Cobordism.identity (word a).length) :=
  rfl

/-- The product of morphisms is the juxtaposition of the cobordisms. -/
theorem tensorHom_heq {a a' b b' : LCobQ} (u : a ⟶ a') (v : b ⟶ b') :
    HEq (LCobQ.tensorHom u v) (LagrangianClass.tensor (g := (word a).length) (f := (word a').length)
      (h := (word b).length) (k := (word b').length) u v) :=
  cast_heq _ _

/-- The product of the identities of two words is the identity of their product. -/
theorem tensorHom_id (a b : LCobQ) : LCobQ.tensorHom (𝟙 a) (𝟙 b) = 𝟙 (tensor a b) := by
  have key : ∀ {m n : ℕ} (e : m = n),
      cast (congrArg₂ LagrangianClass e e) (LagrangianClass.mk (Cobordism.identity m)
        (Cobordism.isLagrangian_identity m)) =
      LagrangianClass.mk (Cobordism.identity n) (Cobordism.isLagrangian_identity n) := by
    rintro m _ rfl; rfl
  refine Eq.trans (congrArg (cast _) ?_) (key (LCobQ.length_tensor a b).symm)
  exact Subtype.ext (TensorClassSanity.tensor_identity _ _)

/-- The product is functorial: a stack of juxtapositions is the juxtaposition of the stacks. -/
theorem tensorHom_interchange {a a' a'' b b' b'' : LCobQ} (u : a ⟶ a') (u' : a' ⟶ a'')
    (v : b ⟶ b') (v' : b' ⟶ b'') :
    LCobQ.tensorHom (u ≫ u') (v ≫ v') = LCobQ.tensorHom u v ≫ LCobQ.tensorHom u' v' :=
  LCobQ.tensorHom_comp u u' v v'

/-- The product of two cubes, as morphisms of the empty word, is the cube. -/
theorem tensorHom_cube :
    LCobQ.tensorHom (a := empty) (a' := empty) (b := empty) (b' := empty) cubeClass cubeClass =
      cubeClass :=
  (cast_eq _ _).trans TensorClassSanity.cube_tensor_cube

/-- The cube of the empty word is a unit on the right, the product word being the word. -/
theorem tensorHom_unit {a a' : LCobQ} (u : a ⟶ a') :
    HEq (LCobQ.tensorHom (b := empty) (b' := empty) u cubeClass) u :=
  (cast_heq _ _).trans (heq_of_eq (LagrangianClass.tensor_cube (g := (word a).length)
    (f := (word a').length) u))

/-- Forgetting the bracketing. -/
def forget : LCobQ ⥤ LCob where
  obj a := LCob.of (word a).length
  map u := u

/-- Forgetting the bracketing is faithful and full, and every genus is the length of a word. -/
theorem forget_equivalence : forget.Faithful ∧ forget.Full ∧ forget.EssSurj :=
  ⟨⟨fun h => h⟩, ⟨fun u => ⟨u, rfl⟩⟩, ⟨fun c => by
    obtain ⟨w, hw⟩ : ∃ w : NonAssocWord Unit, w.length = LCobObj.genus c := by
      induction (LCobObj.genus c) with
      | zero => exact ⟨1, rfl⟩
      | succ n ih =>
        obtain ⟨w, hw⟩ := ih
        exact ⟨w * NonAssocWord.of (), by
          rw [NonAssocWord.length_mul, hw, NonAssocWord.length_of]⟩
    exact ⟨LCobQObj.of w, ⟨eqToIso (congrArg LCob.of hw)⟩⟩⟩⟩

/-- **`LCob_q` is equivalent to `LCob`.** -/
theorem forget_isEquivalence : forget.IsEquivalence :=
  have := forget_equivalence.1
  have := forget_equivalence.2.1
  have := forget_equivalence.2.2
  {}

/-- Words of one length are isomorphic, by the product cobordism of their genus. -/
theorem exists_iso_of_length_eq {a b : LCobQ} (e : (word a).length = (word b).length) :
    ∃ φ : a ≅ b, forget.map φ.hom = eqToHom (congrArg LCob.of e) :=
  have := forget_equivalence.1
  have := forget_equivalence.2.1
  ⟨forget.preimageIso (eqToIso (congrArg LCob.of e)),
    (forget.map_preimage _).trans rfl⟩

/-- **The associator**: `((uv)w)` and `(u(vw))` are different objects, isomorphic by the product
cobordism. -/
theorem exists_associator (a b c : LCobQ) :
    ∃ (φ : tensor (tensor a b) c ≅ tensor a (tensor b c))
      (e : (word (tensor (tensor a b) c)).length = (word (tensor a (tensor b c))).length),
      forget.map φ.hom = eqToHom (congrArg LCob.of e) :=
  have e : (word (tensor (tensor a b) c)).length = (word (tensor a (tensor b c))).length := by
    simp [LCobQ.length_tensor, Nat.add_assoc]
  let ⟨φ, hφ⟩ := exists_iso_of_length_eq e
  ⟨φ, e, hφ⟩

/-- The two bracketings of three letters are isomorphic. -/
theorem bracketings_iso :
    Nonempty (tensor (tensor dot dot) dot ≅ tensor dot (tensor dot dot)) :=
  ⟨(exists_associator dot dot dot).choose⟩

/-- The two bracketings of three letters are isomorphic by the product cobordism of genus `3`. -/
theorem bracketings_iso_identity :
    ∃ φ : tensor (tensor dot dot) dot ≅ tensor dot (tensor dot dot),
      (φ.hom : LagrangianClass 3 3).1 = CobordismClass.mk (Cobordism.identity 3) := by
  obtain ⟨φ, e, hφ⟩ := exists_associator dot dot dot
  exact ⟨φ, congrArg Subtype.val hφ⟩

/-- **The associator is natural**: under the isomorphisms given by the product cobordisms,
`((u ⊗ v) ⊗ w)` is `(u ⊗ (v ⊗ w))`. -/
theorem associator_natural {a a' b b' c c' : LCobQ} (u : a ⟶ a') (v : b ⟶ b') (w : c ⟶ c')
    {φ : tensor (tensor a b) c ≅ tensor a (tensor b c)}
    {φ' : tensor (tensor a' b') c' ≅ tensor a' (tensor b' c')} {e e'}
    (hφ : forget.map φ.hom = eqToHom e) (hφ' : forget.map φ'.hom = eqToHom e') :
    LCobQ.tensorHom (LCobQ.tensorHom u v) w ≫ φ'.hom =
      φ.hom ≫ LCobQ.tensorHom u (LCobQ.tensorHom v w) := by
  have key : ∀ {A B C D : LCob} (e : A = B) (e' : C = D) (x : A ⟶ C) (y : B ⟶ D), HEq x y →
      x ≫ eqToHom e' = eqToHom e ≫ y := by
    rintro A _ C _ rfl rfl x y h
    simp [eq_of_heq h]
  have left : ∀ {p q p' q' l m : ℕ} (e₁ : p = p') (e₂ : q = q') (x : LagrangianClass p q)
      (y : LagrangianClass l m),
      HEq ((cast (congrArg₂ LagrangianClass e₁ e₂) x).tensor y) (x.tensor y) := by
    rintro p q _ _ l m rfl rfl x y
    rfl
  have right : ∀ {p q p' q' l m : ℕ} (e₁ : p = p') (e₂ : q = q') (x : LagrangianClass l m)
      (y : LagrangianClass p q),
      HEq (x.tensor (cast (congrArg₂ LagrangianClass e₁ e₂) y)) (x.tensor y) := by
    rintro p q _ _ l m rfl rfl x y
    rfl
  have := forget_equivalence.1
  refine forget.map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, hφ, hφ']
  refine key _ _ _ _ ((cast_heq _ _).trans ((left (LCobQ.length_tensor a b).symm
    (LCobQ.length_tensor a' b').symm _ _).trans ?_))
  refine HEq.trans ?_ ((cast_heq _ _).trans (right (LCobQ.length_tensor b c).symm
    (LCobQ.length_tensor b' c').symm _ _)).symm
  exact (cast_heq _ _).symm.trans (heq_of_eq (LagrangianClass.tensor_assoc (g := (word a).length)
    (f := (word a').length) (h := (word b).length) (k := (word b').length)
    (l := (word c).length) (m := (word c').length) u v w))

/-- An isomorphism which forgets to a product cobordism still does so beside an identity. -/
theorem forget_tensorHom_id {a a' : LCobQ} (u : a ⟶ a') (b : LCobQ)
    {e : forget.obj a = forget.obj a'} (hu : forget.map u = eqToHom e) :
    (∃ e₁, forget.map (LCobQ.tensorHom u (𝟙 b)) = eqToHom e₁) ∧
      ∃ e₂, forget.map (LCobQ.tensorHom (𝟙 b) u) = eqToHom e₂ := by
  let one : ∀ n, LagrangianClass n n := fun n =>
    LagrangianClass.mk (Cobordism.identity n) (Cobordism.isLagrangian_identity n)
  have key : ∀ {A B : LCob} (e : A = B) (x : A ⟶ B), HEq x (𝟙 A) → x = eqToHom e := by
    rintro A _ rfl x h
    exact eq_of_heq h
  have congr₁ : ∀ {m n : ℕ}, m = n → HEq (one m) (one n) := by
    rintro m _ rfl; rfl
  have beside : ∀ {m n l : ℕ}, m = n → ∀ x : LagrangianClass m n, HEq x (one m) →
      HEq (x.tensor (one l)) (one (m + l)) ∧ HEq ((one l).tensor x) (one (l + m)) := by
    rintro m _ l rfl x h
    rw [eq_of_heq h]
    exact ⟨heq_of_eq (Subtype.ext (TensorClassSanity.tensor_identity m l)),
      heq_of_eq (Subtype.ext (TensorClassSanity.tensor_identity l m))⟩
  have hlen : (word a).length = (word a').length := congrArg LCobObj.genus e
  have hu' : HEq (u : LagrangianClass (word a).length (word a').length) (one (word a).length) := by
    have idem : ∀ {A B : LCob} (e : A = B), HEq (eqToHom e) (𝟙 A) := by
      rintro A _ rfl; rfl
    exact (heq_of_eq hu).trans (idem e)
  refine ⟨⟨?_, key _ _ ?_⟩, ⟨?_, key _ _ ?_⟩⟩
  · exact congrArg LCob.of (show (word (tensor a b)).length = (word (tensor a' b)).length by
      rw [LCobQ.length_tensor, LCobQ.length_tensor, hlen])
  · exact (cast_heq _ _).trans ((beside hlen u hu').1.trans
      (congr₁ (LCobQ.length_tensor a b).symm))
  · exact congrArg LCob.of (show (word (tensor b a)).length = (word (tensor b a')).length by
      rw [LCobQ.length_tensor, LCobQ.length_tensor, hlen])
  · exact (cast_heq _ _).trans ((beside hlen u hu').2.trans
      (congr₁ (LCobQ.length_tensor b a).symm))

/-- **The pentagon**: the two ways from `(((uv)w)z)` to `(u(v(wz)))` by associators agree. -/
theorem pentagon (a b c d : LCobQ)
    {α : ∀ x y z : LCobQ, tensor (tensor x y) z ≅ tensor x (tensor y z)}
    (hα : ∀ x y z, ∃ e, forget.map (α x y z).hom = eqToHom e) :
    LCobQ.tensorHom (α a b c).hom (𝟙 d) ≫ (α a (tensor b c) d).hom ≫
        LCobQ.tensorHom (𝟙 a) (α b c d).hom =
      (α (tensor a b) c d).hom ≫ (α a b (tensor c d)).hom := by
  obtain ⟨e₁, h₁⟩ := (forget_tensorHom_id _ d (hα a b c).choose_spec).1
  obtain ⟨e₂, h₂⟩ := (forget_tensorHom_id _ a (hα b c d).choose_spec).2
  obtain ⟨e₃, h₃⟩ := hα a (tensor b c) d
  obtain ⟨e₄, h₄⟩ := hα (tensor a b) c d
  obtain ⟨e₅, h₅⟩ := hα a b (tensor c d)
  have := forget_equivalence.1
  refine forget.map_injective ?_
  simp only [Functor.map_comp, h₁, h₂, h₃, h₄, h₅, eqToHom_trans]

/-- A letter put to the right, or to the left, of a word is what comes of putting the word for
the first, or the second, letter of the pair `(••)`. -/
theorem tensor_substitute (a : LCobQ) :
    word (tensor a dot) =
        NonAssocWord.substAt (word a) (FreeMagma.of () * FreeMagma.of ()) 0 ∧
      word (tensor dot a) =
        NonAssocWord.substAt (word a) (FreeMagma.of () * FreeMagma.of ()) 1 := by
  constructor <;> rfl

/-- **The twist of the letter, left or right of the letter**, is the twist of the first or of
the second handle of the pair. -/
theorem tensorHom_twist {N : Cobordism 1 1} {Q R : Cobordism (1 + 1) (1 + 1)}
    (hN : IsTwistCylinder 0 N) (hQ : IsTwistCylinder ((0 : Fin 1).castAdd 1) Q)
    (hR : IsTwistCylinder ((0 : Fin 1).natAdd 1) R) :
    LCobQ.tensorHom (a := dot) (a' := dot) (LagrangianClass.mk N hN.isLagrangian) (𝟙 dot) =
        LagrangianClass.mk Q hQ.isLagrangian ∧
      LCobQ.tensorHom (b := dot) (b' := dot) (𝟙 dot) (LagrangianClass.mk N hN.isLagrangian) =
        LagrangianClass.mk R hR.isLagrangian :=
  ⟨(cast_eq _ _).trans (Subtype.ext (CobordismClass.tensor_mk (hN.isTensor_left hQ))),
    (cast_eq _ _).trans (Subtype.ext (CobordismClass.tensor_mk (hN.isTensor_right hR)))⟩

/-- **The product of morphisms is not commutative**: the twist left of the letter differs from
the twist right of it. -/
theorem tensorHom_twist_ne {N : Cobordism 1 1} (hN : IsTwistCylinder 0 N) :
    LCobQ.tensorHom (a := dot) (a' := dot) (LagrangianClass.mk N hN.isLagrangian) (𝟙 dot) ≠
      LCobQ.tensorHom (b := dot) (b' := dot) (𝟙 dot) (LagrangianClass.mk N hN.isLagrangian) :=
  fun e => by
    obtain ⟨Q, hQ⟩ := exists_isTwistCylinder ((0 : Fin 1).castAdd 1)
    obtain ⟨R, hR⟩ := exists_isTwistCylinder ((0 : Fin 1).natAdd 1)
    have e' := ((tensorHom_twist hN hQ hR).1.symm.trans e).trans (tensorHom_twist hN hQ hR).2
    exact IsTwistCylinder.not_equivalent (by decide) hQ hR
      (Cobordism.equivalent_of_mk_eq (congrArg Subtype.val e'))

/-- **A morphism of the letter that is not the identity**: the cylinder of the twist of the handle
exists, and it is not the product cobordism. -/
theorem exists_twist_ne_id :
    ∃ (N : Cobordism 1 1) (hN : IsTwistCylinder 0 N),
      LagrangianClass.mk N hN.isLagrangian ≠ (𝟙 dot : LagrangianClass 1 1) := by
  obtain ⟨N, hN⟩ := exists_isTwistCylinder (0 : Fin 1)
  refine ⟨N, hN, fun e => tensorHom_twist_ne hN ?_⟩
  exact (congrArg (fun u : dot ⟶ dot => LCobQ.tensorHom u (𝟙 dot)) e).trans
    (congrArg (fun u : dot ⟶ dot => LCobQ.tensorHom (𝟙 dot) u) e).symm

/-- **The first factor stands on the left**: there is a morphism of the letter whose product with
the identity is the twist of the first handle of the pair, and not that of the second, while the
product in the other order is the twist of the second handle. -/
theorem exists_tensorHom_twist :
    ∃ (u : dot ⟶ dot) (Q R : Cobordism (1 + 1) (1 + 1)) (hQ : IsTwistCylinder 0 Q)
      (hR : IsTwistCylinder 1 R),
      LCobQ.tensorHom u (𝟙 dot) = LagrangianClass.mk Q hQ.isLagrangian ∧
        LCobQ.tensorHom (𝟙 dot) u = LagrangianClass.mk R hR.isLagrangian ∧
        LagrangianClass.mk Q hQ.isLagrangian ≠ LagrangianClass.mk R hR.isLagrangian := by
  obtain ⟨N, hN⟩ := exists_isTwistCylinder (0 : Fin 1)
  obtain ⟨Q, hQ⟩ := exists_isTwistCylinder ((0 : Fin 1).castAdd 1)
  obtain ⟨R, hR⟩ := exists_isTwistCylinder ((0 : Fin 1).natAdd 1)
  exact ⟨LagrangianClass.mk N hN.isLagrangian, Q, R, hQ, hR, (tensorHom_twist hN hQ hR).1,
    (tensorHom_twist hN hQ hR).2, fun e => IsTwistCylinder.not_equivalent (by decide) hQ hR
      (Cobordism.equivalent_of_mk_eq (congrArg Subtype.val e))⟩

end FiniteTypeFoundations.LCobQSanity

end
