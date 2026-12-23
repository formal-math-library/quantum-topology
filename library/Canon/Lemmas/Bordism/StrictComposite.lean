/-
Composites of strict homomorphisms.
-/
import Canon.Bordism.Bicategory

/-!
# Composites of strict homomorphisms

Strict homomorphisms of bicategories, and strict symmetric monoidal homomorphisms, given by their
three maps (`BordismB.BicategoryCells`, `BordismB.MonoidalCells`), compose, and the identity maps
are one.  So symmetric monoidal bicategories and strict homomorphisms form a 1-category.

## Main definitions

* `BordismB.BicategoryCells.GoesTo hom f F`: the map `hom` takes the 1-cell `f` to `F`.

## Main results

* `BordismB.BicategoryCells.id`, `BordismB.BicategoryCells.comp`.
* `BordismB.MonoidalCells.id`, `BordismB.MonoidalCells.comp`.
-/

open CategoryTheory Bicategory

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

namespace BordismB

namespace BicategoryCells

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] {obj : C → D}
  {hom : ∀ {a b : C}, (a ⟶ b) → (obj a ⟶ obj b)}
  {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) → (hom f ⟶ hom g)}

/-- The identity maps are a strict homomorphism. -/
theorem id (D : Bicat.{w₂, v₂, u₂}) :
    BicategoryCells D D (fun a => a) (fun f => f) (fun η => η) :=
  ⟨⟨StrictPseudofunctor.id D, rfl⟩⟩

/-- The composite of two strict homomorphisms is strict. -/
theorem comp {E : Bicat.{w₃, v₃, u₃}} {obj' : D → E}
    {hom' : ∀ {a b : D}, (a ⟶ b) → (obj' a ⟶ obj' b)}
    {hom₂' : ∀ {a b : D} {f g : a ⟶ b}, (f ⟶ g) → (hom' f ⟶ hom' g)}
    (K : BicategoryCells (.of D) C obj hom hom₂) (K' : BicategoryCells E D obj' hom' hom₂') :
    BicategoryCells E C (fun a => obj' (obj a)) (fun f => hom' (hom f))
      (fun η => hom₂' (hom₂ η)) := by
  obtain ⟨F, hF⟩ := K.exists_strictPseudofunctor
  obtain ⟨G, hG⟩ := K'.exists_strictPseudofunctor
  exact ⟨F.comp G, congrArg₂ PrelaxFunctorStruct.comp hF hG⟩

/-- The map `hom` takes the 1-cell `f` to `F`, and its ends to those of `F`. -/
def GoesTo (hom : ∀ {a b : C}, (a ⟶ b) → (obj a ⟶ obj b)) {a b : C} (f : a ⟶ b) {X Y : D}
    (F : X ⟶ Y) : Prop :=
  obj a = X ∧ obj b = Y ∧ HEq (hom f) F

variable {a b c : C} {X Y Z : D}

/-- A 1-cell goes to its value. -/
theorem GoesTo.refl (f : a ⟶ b) : GoesTo hom f (hom f) :=
  ⟨rfl, rfl, HEq.rfl⟩

/-- An identity goes to the identity. -/
theorem goesTo_id (K : BicategoryCells (.of D) C obj hom hom₂) (h : obj a = X) :
    GoesTo hom (𝟙 a) (𝟙 X) := by
  obtain ⟨F, e⟩ := K.exists_strictPseudofunctor
  subst h
  have h : ∀ G : PrelaxFunctorStruct C D, F.toPrelaxFunctorStruct = G → G.map (𝟙 a) = 𝟙 (G.obj a) :=
    fun G h => h ▸ F.map_id a
  exact ⟨rfl, rfl, heq_of_eq (h _ e)⟩

/-- A composite goes to the composite. -/
theorem GoesTo.comp (K : BicategoryCells (.of D) C obj hom hom₂) {f : a ⟶ b} {g : b ⟶ c}
    {F : X ⟶ Y} {G : Y ⟶ Z} (hf : GoesTo hom f F) (hg : GoesTo hom g G) :
    GoesTo hom (f ≫ g) (F ≫ G) := by
  obtain ⟨F', e⟩ := K.exists_strictPseudofunctor
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨-, rfl, hg⟩ := hg
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  have h : ∀ G : PrelaxFunctorStruct C D, F'.toPrelaxFunctorStruct = G →
      G.map (f ≫ g) = G.map f ≫ G.map g := fun G h => h ▸ F'.map_comp f g
  exact ⟨rfl, rfl, heq_of_eq (h _ e)⟩

/-- Maps take equal 2-cells to equal ones. -/
theorem GoesTo.map₂ {E : Type u₃} [Bicategory.{w₃, v₃} E] {obj' : D → E}
    {hom' : ∀ {a b : D}, (a ⟶ b) → (obj' a ⟶ obj' b)}
    (hom₂' : ∀ {a b : D} {f g : a ⟶ b}, (f ⟶ g) → (hom' f ⟶ hom' g)) {f g : a ⟶ b} {η : f ⟶ g}
    {F G : X ⟶ Y} {θ : F ⟶ G} (hf : GoesTo hom f F) (hg : GoesTo hom g G) (h : HEq (hom₂ η) θ) :
    HEq (hom₂' (hom₂ η)) (hom₂' θ) := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨-, -, hg⟩ := hg
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq h
  rfl

/-- Maps take equal 1-cells to equal ones. -/
theorem GoesTo.map {E : Type u₃} [Bicategory.{w₃, v₃} E] {obj' : D → E}
    (hom' : ∀ {a b : D}, (a ⟶ b) → (obj' a ⟶ obj' b)) {f : a ⟶ b} {F : X ⟶ Y}
    (hf : GoesTo hom f F) : HEq (hom' (hom f)) (hom' F) := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain rfl := eq_of_heq hf
  rfl

end BicategoryCells

namespace MonoidalCells

open BicategoryCells

/-- The identity maps are a strict symmetric monoidal homomorphism. -/
theorem id (M : SymMonBicat.{w₁, v₁, u₁}) :
    MonoidalCells M M (fun a => a) (fun f => f) (fun η => η) where
  toBicategoryCells := BicategoryCells.id _
  map_tensorObj _ _ := rfl
  map_tensorUnit := rfl
  map_tensorHom _ _ := HEq.rfl
  map_tensorMap₂ _ _ := HEq.rfl
  map_tensorIdIso _ _ := HEq.rfl
  map_tensorMapComp _ _ _ _ := HEq.rfl
  map_associator _ _ _ := ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  map_assocNat _ _ _ := HEq.rfl
  map_pentagonator _ _ _ _ := HEq.rfl
  map_leftUnitor _ := ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  map_leftUnitorNat _ := HEq.rfl
  map_rightUnitor _ := ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  map_rightUnitorNat _ := HEq.rfl
  map_twoUnitors _ _ := ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩
  map_braiding _ _ := ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  map_braidingNat _ _ := HEq.rfl
  map_hexagonators _ _ _ := ⟨HEq.rfl, HEq.rfl⟩
  map_syllepsis _ _ := HEq.rfl

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}
  {obj : M.carrier → N.carrier} {hom : ∀ {a b : M.carrier}, (a ⟶ b) → (obj a ⟶ obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (hom f ⟶ hom g)}
  {a a' b b' c d : M.carrier} {X X' Y Y' Z W : N.carrier}

section GoesTo

variable (K : MonoidalCells N M obj hom hom₂)

include K

/-- The value at a tensor product is the tensor product of the values. -/
theorem obj_tensorObj (ha : obj a = X) (hb : obj b = Y) :
    obj (M.monoidal.tensorObj a b) = N.monoidal.tensorObj X Y := by
  subst ha hb
  exact K.map_tensorObj a b

/-- A tensor product of 1-cells goes to the tensor product. -/
theorem goesTo_tensorHom {f : a ⟶ a'} {g : b ⟶ b'} {F : X ⟶ X'} {G : Y ⟶ Y'}
    (hf : GoesTo hom f F) (hg : GoesTo hom g G) :
    GoesTo hom (M.monoidal.tensorHom f g) (N.monoidal.tensorHom F G) := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨rfl, rfl, hg⟩ := hg
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact ⟨K.map_tensorObj a b, K.map_tensorObj a' b', K.map_tensorHom f g⟩

/-- The associator and its inverse go to the associator and its inverse. -/
theorem goesTo_associator (ha : obj a = X) (hb : obj b = Y) (hc : obj c = Z) :
    GoesTo hom (M.monoidal.assocApp a b c) (N.monoidal.assocApp X Y Z) ∧
      GoesTo hom (M.monoidal.assocInvApp a b c) (N.monoidal.assocInvApp X Y Z) := by
  have h₁ := K.obj_tensorObj (K.obj_tensorObj ha hb) hc
  have h₂ := K.obj_tensorObj ha (K.obj_tensorObj hb hc)
  subst ha hb hc
  exact ⟨⟨h₁, h₂, (K.map_associator a b c).1⟩, h₂, h₁, (K.map_associator a b c).2.1⟩

/-- The left unitor and its inverse go to the left unitor and its inverse. -/
theorem goesTo_leftUnitor (ha : obj a = X) :
    GoesTo hom (M.monoidal.tensorUnit.lApp a) (N.monoidal.tensorUnit.lApp X) ∧
      GoesTo hom (M.monoidal.tensorUnit.leftUnitor.inv.app a)
        (N.monoidal.tensorUnit.leftUnitor.inv.app X) := by
  have h := K.obj_tensorObj K.map_tensorUnit ha
  subst ha
  exact ⟨⟨h, rfl, (K.map_leftUnitor a).1⟩, rfl, h, (K.map_leftUnitor a).2.1⟩

/-- The right unitor and its inverse go to the right unitor and its inverse. -/
theorem goesTo_rightUnitor (ha : obj a = X) :
    GoesTo hom (M.monoidal.tensorUnit.rApp a) (N.monoidal.tensorUnit.rApp X) ∧
      GoesTo hom (M.monoidal.tensorUnit.rightUnitor.inv.app a)
        (N.monoidal.tensorUnit.rightUnitor.inv.app X) := by
  have h := K.obj_tensorObj ha K.map_tensorUnit
  subst ha
  exact ⟨⟨h, rfl, (K.map_rightUnitor a).1⟩, rfl, h, (K.map_rightUnitor a).2.1⟩

/-- The braiding and its inverse go to the braiding and its inverse. -/
theorem goesTo_braiding (ha : obj a = X) (hb : obj b = Y) :
    GoesTo hom (M.symmetric.braiding.bApp a b) (N.symmetric.braiding.bApp X Y) ∧
      GoesTo hom (M.symmetric.braiding.bInvApp a b) (N.symmetric.braiding.bInvApp X Y) := by
  have h₁ := K.obj_tensorObj ha hb
  have h₂ := K.obj_tensorObj hb ha
  subst ha hb
  exact ⟨⟨h₁, h₂, (K.map_braiding a b).1⟩, h₂, h₁, (K.map_braiding a b).2.1⟩

end GoesTo

/-- The composite of two strict symmetric monoidal homomorphisms is strict. -/
theorem comp {P : SymMonBicat.{w₃, v₃, u₃}} {obj' : N.carrier → P.carrier}
    {hom' : ∀ {a b : N.carrier}, (a ⟶ b) → (obj' a ⟶ obj' b)}
    {hom₂' : ∀ {a b : N.carrier} {f g : a ⟶ b}, (f ⟶ g) → (hom' f ⟶ hom' g)}
    (K : MonoidalCells N M obj hom hom₂) (K' : MonoidalCells P N obj' hom' hom₂') :
    MonoidalCells P M (fun a => obj' (obj a)) (fun f => hom' (hom f))
      (fun η => hom₂' (hom₂ η)) := by
  have κ := K.toBicategoryCells
  have hi : ∀ a : M.carrier, GoesTo hom (𝟙 a) (𝟙 (obj a)) := fun a => goesTo_id κ rfl
  have ha : ∀ a b c : M.carrier, GoesTo hom (M.monoidal.assocApp a b c)
      (N.monoidal.assocApp (obj a) (obj b) (obj c)) := fun _ _ _ =>
    (K.goesTo_associator rfl rfl rfl).1
  have hb : ∀ a b : M.carrier, GoesTo hom (M.symmetric.braiding.bApp a b)
      (N.symmetric.braiding.bApp (obj a) (obj b)) := fun _ _ => (K.goesTo_braiding rfl rfl).1
  exact {
    toBicategoryCells := κ.comp K'.toBicategoryCells
    map_tensorObj a b := (congrArg obj' (K.map_tensorObj a b)).trans (K'.map_tensorObj _ _)
    map_tensorUnit := (congrArg obj' K.map_tensorUnit).trans K'.map_tensorUnit
    map_tensorHom f g := ((K.goesTo_tensorHom (.refl f) (.refl g)).map hom').trans
      (K'.map_tensorHom _ _)
    map_tensorMap₂ η θ := (GoesTo.map₂ hom₂' (K.goesTo_tensorHom (.refl _) (.refl _))
      (K.goesTo_tensorHom (.refl _) (.refl _)) (K.map_tensorMap₂ η θ)).trans
      (K'.map_tensorMap₂ _ _)
    map_tensorIdIso a b := (GoesTo.map₂ hom₂' (K.goesTo_tensorHom (hi a) (hi b))
      (goesTo_id κ (K.map_tensorObj a b)) (K.map_tensorIdIso a b)).trans (K'.map_tensorIdIso _ _)
    map_tensorMapComp f f' g g' := (GoesTo.map₂ hom₂'
      (K.goesTo_tensorHom (.comp κ (.refl f) (.refl f')) (.comp κ (.refl g) (.refl g')))
      (.comp κ (K.goesTo_tensorHom (.refl f) (.refl g)) (K.goesTo_tensorHom (.refl f') (.refl g')))
      (K.map_tensorMapComp f f' g g')).trans (K'.map_tensorMapComp _ _ _ _)
    map_associator a b c :=
      have h := K.goesTo_associator (a := a) (b := b) (c := c) rfl rfl rfl
      have h' := K'.map_associator (obj a) (obj b) (obj c)
      ⟨(h.1.map hom').trans h'.1, (h.2.map hom').trans h'.2.1,
        (GoesTo.map₂ hom₂' (goesTo_id κ h.1.1) (h.1.comp κ h.2)
          (K.map_associator a b c).2.2.1).trans h'.2.2.1,
        (GoesTo.map₂ hom₂' (h.2.comp κ h.1) (goesTo_id κ h.2.1)
          (K.map_associator a b c).2.2.2).trans h'.2.2.2⟩
    map_assocNat f g h := (GoesTo.map₂ hom₂'
      (.comp κ (K.goesTo_tensorHom (K.goesTo_tensorHom (.refl f) (.refl g)) (.refl h)) (ha _ _ _))
      (.comp κ (ha _ _ _) (K.goesTo_tensorHom (.refl f) (K.goesTo_tensorHom (.refl g) (.refl h))))
      (K.map_assocNat f g h)).trans (K'.map_assocNat _ _ _)
    map_pentagonator a b c d := (GoesTo.map₂ hom₂'
      (.comp κ (K.goesTo_tensorHom (ha a b c) (hi d))
        (.comp κ (K.goesTo_associator rfl (K.map_tensorObj b c) rfl).1
          (K.goesTo_tensorHom (hi a) (ha b c d))))
      (.comp κ (K.goesTo_associator (K.map_tensorObj a b) rfl rfl).1
        (K.goesTo_associator rfl rfl (K.map_tensorObj c d)).1)
      (K.map_pentagonator a b c d)).trans (K'.map_pentagonator _ _ _ _)
    map_leftUnitor a :=
      have h := K.goesTo_leftUnitor (a := a) rfl
      have h' := K'.map_leftUnitor (obj a)
      ⟨(h.1.map hom').trans h'.1, (h.2.map hom').trans h'.2.1,
        (GoesTo.map₂ hom₂' (goesTo_id κ h.1.1) (h.1.comp κ h.2)
          (K.map_leftUnitor a).2.2.1).trans h'.2.2.1,
        (GoesTo.map₂ hom₂' (h.2.comp κ h.1) (goesTo_id κ h.2.1)
          (K.map_leftUnitor a).2.2.2).trans h'.2.2.2⟩
    map_leftUnitorNat f := (GoesTo.map₂ hom₂'
      (.comp κ (K.goesTo_tensorHom (goesTo_id κ K.map_tensorUnit) (.refl f))
        (K.goesTo_leftUnitor rfl).1)
      (.comp κ (K.goesTo_leftUnitor rfl).1 (.refl f))
      (K.map_leftUnitorNat f)).trans (K'.map_leftUnitorNat _)
    map_rightUnitor a :=
      have h := K.goesTo_rightUnitor (a := a) rfl
      have h' := K'.map_rightUnitor (obj a)
      ⟨(h.1.map hom').trans h'.1, (h.2.map hom').trans h'.2.1,
        (GoesTo.map₂ hom₂' (goesTo_id κ h.1.1) (h.1.comp κ h.2)
          (K.map_rightUnitor a).2.2.1).trans h'.2.2.1,
        (GoesTo.map₂ hom₂' (h.2.comp κ h.1) (goesTo_id κ h.2.1)
          (K.map_rightUnitor a).2.2.2).trans h'.2.2.2⟩
    map_rightUnitorNat f := (GoesTo.map₂ hom₂'
      (.comp κ (K.goesTo_tensorHom (.refl f) (goesTo_id κ K.map_tensorUnit))
        (K.goesTo_rightUnitor rfl).1)
      (.comp κ (K.goesTo_rightUnitor rfl).1 (.refl f))
      (K.map_rightUnitorNat f)).trans (K'.map_rightUnitorNat _)
    map_twoUnitors a b :=
      have h := K.map_twoUnitors a b
      have h' := K'.map_twoUnitors (obj a) (obj b)
      have hl := K.goesTo_leftUnitor (a := b) rfl
      have hr := K.goesTo_rightUnitor (a := a) rfl
      ⟨(GoesTo.map₂ hom₂' (K.goesTo_tensorHom (K.goesTo_leftUnitor rfl).1 (hi b))
          (.comp κ (K.goesTo_associator K.map_tensorUnit rfl rfl).1
            (K.goesTo_leftUnitor (K.map_tensorObj a b)).1) h.1).trans h'.1,
        (GoesTo.map₂ hom₂' (K.goesTo_tensorHom hr.1 (hi b))
          (.comp κ (K.goesTo_associator rfl K.map_tensorUnit rfl).1
            (K.goesTo_tensorHom (hi a) hl.1)) h.2.1).trans h'.2.1,
        (GoesTo.map₂ hom₂' (K.goesTo_rightUnitor (K.map_tensorObj a b)).1
          (.comp κ (K.goesTo_associator rfl rfl K.map_tensorUnit).1
            (K.goesTo_tensorHom (hi a) (K.goesTo_rightUnitor rfl).1)) h.2.2).trans h'.2.2⟩
    map_braiding a b :=
      have h := K.goesTo_braiding (a := a) (b := b) rfl rfl
      have h' := K'.map_braiding (obj a) (obj b)
      ⟨(h.1.map hom').trans h'.1, (h.2.map hom').trans h'.2.1,
        (GoesTo.map₂ hom₂' (goesTo_id κ h.1.1) (h.1.comp κ h.2)
          (K.map_braiding a b).2.2.1).trans h'.2.2.1,
        (GoesTo.map₂ hom₂' (h.2.comp κ h.1) (goesTo_id κ h.2.1)
          (K.map_braiding a b).2.2.2).trans h'.2.2.2⟩
    map_braidingNat f g := (GoesTo.map₂ hom₂'
      (.comp κ (K.goesTo_tensorHom (.refl f) (.refl g)) (hb _ _))
      (.comp κ (hb _ _) (K.goesTo_tensorHom (.refl g) (.refl f)))
      (K.map_braidingNat f g)).trans (K'.map_braidingNat _ _)
    map_hexagonators a b c :=
      have h := K.map_hexagonators a b c
      have h' := K'.map_hexagonators (obj a) (obj b) (obj c)
      have ha' : ∀ a b c : M.carrier, GoesTo hom (M.monoidal.assocInvApp a b c)
          (N.monoidal.assocInvApp (obj a) (obj b) (obj c)) := fun _ _ _ =>
        (K.goesTo_associator rfl rfl rfl).2
      ⟨(GoesTo.map₂ hom₂' (.comp κ (ha a b c)
            (.comp κ (K.goesTo_braiding rfl (K.map_tensorObj b c)).1 (ha b c a)))
          (.comp κ (K.goesTo_tensorHom (hb a b) (hi c))
            (.comp κ (ha b a c) (K.goesTo_tensorHom (hi b) (hb a c)))) h.1).trans h'.1,
        (GoesTo.map₂ hom₂' (.comp κ (ha' a b c)
            (.comp κ (K.goesTo_braiding (K.map_tensorObj a b) rfl).1 (ha' c a b)))
          (.comp κ (K.goesTo_tensorHom (hi a) (hb b c))
            (.comp κ (ha' a c b) (K.goesTo_tensorHom (hb a c) (hi b)))) h.2).trans h'.2⟩
    map_syllepsis a b := (GoesTo.map₂ hom₂' (hb a b) (K.goesTo_braiding rfl rfl).2
      (K.map_syllepsis a b)).trans (K'.map_syllepsis _ _) }

end MonoidalCells

end BordismB
