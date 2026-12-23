import Canon.HigherFusion.FusionTwo.ModuleFunctor
import Canon.Lemmas.Bicategory.ConnectedIntegerModel
import Canon.Lemmas.Bicategory.DiscDeloop
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscBase
import Canon.Lemmas.HigherFusion.FusionTwo.Module.OrderModel
import Canon.Models.ThinMonoidBicat
import Mathlib.Data.ZMod.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ConnectedTrivial

/-!
# Tests of module 2-functors

The unit of the monoidal 2-category that acts satisfies all four equations of a monoidal unit.
Between actions of a monoid on sets a module 2-functor is an equivariant map. On the regular
module of `DiscDeloop G A` the two axioms are evaluated for the identity pseudofunctor, so that the
module 2-functors over it are 3-cocycles, and the comparisons of module transformations over it are
the cocycles. In the connected integers, where any two objects are joined by a 1-morphism, the
modifications of a module 2-functor are constant. In the ordered set `ℕ`, where
1-morphisms are inequalities, a module 2-functor from the translations to the trivial action is
constant, as `χ` must consist of equivalences. In a bicategory whose objects are all joined by
1-morphisms the cells of a module 2-functor over the identity, and the comparisons of a module
transformation, do not depend on the objects, as they are modifications. When a monoid acts
trivially on such a bicategory, the comparisons over the identity are its additive functions.
-/

namespace HigherFusion.ModuleTwoFunctorSanity

open CategoryTheory Bicategory DiscDeloop ThinMonoidBicat DiscBase
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

section General

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

/-- A module 2-functor commutes with the action up to equivalence. -/
theorem act_equivalent (F : ModuleTwoFunctor A B) (c : C) (m : M) :
    ∃ g : F.obj (A.actObj c m) ⟶ B.actObj c (F.obj m),
      Nonempty (F.χApp c m ≫ g ≅ 𝟙 _) ∧ Nonempty (g ≫ F.χApp c m ≅ 𝟙 _) := by
  obtain ⟨e, he⟩ := F.χ_isEquivalence (c, m)
  exact ⟨e.inv, ⟨whiskerRightIso (eqToIso he.symm) _ ≪≫ e.unit.symm⟩,
    ⟨whiskerLeftIso _ (eqToIso he.symm) ≪≫ e.counit⟩⟩

/-- The comparison of the two actions is an equivalence. -/
theorem isEquivalence_χApp (F : ModuleTwoFunctor A B) (c : C) (m : M) :
    Bicategory.IsEquivalence (F.χApp c m) := by
  obtain ⟨g, ⟨e⟩, ⟨e'⟩⟩ := act_equivalent F c m
  exact ⟨g, ⟨e.symm⟩, ⟨e'⟩⟩

/-- The unit `I` of the monoidal 2-category that acts, at which the cells `γ` and the unit axiom
are formed, satisfies the four equations of a monoidal unit, one for each place of `I` among four
objects. Those for the second and for the third place are fields of `MonoidalBicategory`; the other
two follow from these and the associahedron equation. -/
theorem unitPrisms (MC : MonoidalBicategory C) :
    MC.twoUnitors.UnitPrism₁ MC.pentagonator ∧ MC.twoUnitors.UnitPrism₂ MC.pentagonator ∧
      MC.twoUnitors.UnitPrism₃ MC.pentagonator ∧ MC.twoUnitors.UnitPrism₄ MC.pentagonator :=
  ⟨Checks.MonoidalBicategory.unitPrism₁ MC.associahedron MC.unitPrism₂, MC.unitPrism₂,
    MC.unitPrism₃, Checks.MonoidalBicategory.unitPrism₄ MC.associahedron MC.unitPrism₃⟩

variable {F H : ModuleTwoFunctor A B}

open ModuleTwoFunctor.Transformation

/-- The identity of a module transformation is a module modification. -/
theorem isModuleModification_id (θ : ModuleTwoFunctor.Transformation F H) :
    IsModuleModification (θ := θ) (θ' := θ) (𝟙 θ.trans) := fun c m => by
  have h := B.act.map₂_id ((𝟙 c : c ⟶ c) ×ₘ θ.trans.app m)
  have h' : F.χApp c m ◁ (𝟙 θ.trans : θ.trans ⟶ θ.trans).as.app (A.actObj c m) = 𝟙 _ :=
    whiskerLeft_id _ _
  rw [h', Category.id_comp]
  exact ((congrArg (_ ≫ · ▷ H.χApp c m) h).trans
    ((congrArg (_ ≫ ·) (id_whiskerRight _ _)).trans (Category.comp_id _))).symm

/-- Module modifications compose. -/
theorem isModuleModification_comp {θ θ' θ'' : ModuleTwoFunctor.Transformation F H}
    {Γ : θ.trans ⟶ θ'.trans} {Γ' : θ'.trans ⟶ θ''.trans} (h : IsModuleModification Γ)
    (h' : IsModuleModification Γ') :
    IsModuleModification (θ := θ) (θ' := θ'') (Γ ≫ Γ') := fun c m => by
  let p (u : ModuleTwoFunctor.Transformation F H) := (𝟙 c : c ⟶ c) ×ₘ u.trans.app m
  have e := B.act.map₂_comp (f := p θ) (g := p θ') (h := p θ'') (𝟙 (𝟙 c) ×ₘ Γ.as.app m)
    (𝟙 (𝟙 c) ×ₘ Γ'.as.app m)
  have e' : F.χApp c m ◁ (Γ ≫ Γ').as.app (A.actObj c m) =
      F.χApp c m ◁ Γ.as.app (A.actObj c m) ≫ F.χApp c m ◁ Γ'.as.app (A.actObj c m) :=
    whiskerLeft_comp _ _ _
  rw [e', Category.assoc, h' c m, reassoc_of% h c m, ← comp_whiskerRight, ← e]
  congr 3
  exact congrArg (· ×ₘ _) (Category.comp_id _)

end General

section MonoidActions

variable {G : Type} [AddMonoid G] {X Y : Type}

/-- A module 2-functor between sets with actions of a monoid is an equivariant map. -/
theorem equivariant {A : ModuleTwoCategory (tM G) (ThinPt X)}
    {B : ModuleTwoCategory (tM G) (ThinPt Y)} (F : ModuleTwoFunctor A B) (a : G) (x : X) :
    F.obj (A.actObj ⟨a⟩ ⟨x⟩) = B.actObj ⟨a⟩ (F.obj ⟨x⟩) :=
  (F.χApp ⟨a⟩ ⟨x⟩).eq.symm

/-- An equivariant map is a module 2-functor. -/
def ofEquivariant {A : ModuleTwoCategory (tM G) (ThinPt X)}
    {B : ModuleTwoCategory (tM G) (ThinPt Y)} (ψ : X → Y)
    (h : ∀ a x, B.actObj a ⟨ψ x⟩ = ⟨ψ (A.actObj a ⟨x⟩).val⟩) : ModuleTwoFunctor A B where
  toPseudofunctor := tMap ψ
  χ := tTrans fun p => h p.1 p.2.val
  χ_isEquivalence := fun p => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := ⟨h p.1 p.2.val⟩)
    (g := ⟨(h p.1 p.2.val).symm⟩) (tIso _ _) (tIso _ _), rfl⟩
  ω _ _ _ := tIso _ _
  ω_naturality _ _ _ := cell_eq _ _
  γ _ := tIso _ _
  γ_naturality _ := cell_eq _ _
  assoc_axiom _ _ _ _ := cell_eq _ _
  unit_axiom _ _ := cell_eq _ _

/-- Between sets with actions of a monoid a map underlies the data of a module 2-functor exactly
when it is equivariant. -/
theorem exists_data_iff {A : ModuleTwoCategory (tM G) (ThinPt X)}
    {B : ModuleTwoCategory (tM G) (ThinPt Y)} (ψ : X → Y) :
    (∃ F : ModuleTwoFunctorData A B, ∀ x, F.obj ⟨x⟩ = ⟨ψ x⟩) ↔
      ∀ a x, B.actObj a ⟨ψ x⟩ = ⟨ψ (A.actObj a ⟨x⟩).val⟩ := by
  refine ⟨fun ⟨F, h⟩ a x => ?_, fun h => ⟨(ofEquivariant ψ h).toModuleTwoFunctorData, fun _ => rfl⟩⟩
  have e := (F.χApp a ⟨x⟩).eq
  rw [h x] at e
  exact e.trans (h _)

/-- A translation of `ℕ` commutes with the translations, so it is a module 2-functor. -/
theorem translation_example : ∃ F : ModuleTwoFunctor (ModuleTwoCategory.regular (tM ℕ))
    (ModuleTwoCategory.regular (tM ℕ)), F.obj ⟨1⟩ = ⟨3⟩ :=
  ⟨ofEquivariant (fun x => x + 2) fun a x => ThinPt.ext (Nat.add_assoc a.val x 2).symm, rfl⟩

/-- Doubling does not commute with translation by `1`, so no module 2-functor doubles. -/
theorem no_doubling (F : ModuleTwoFunctor (ModuleTwoCategory.regular (tM ℕ))
    (ModuleTwoCategory.regular (tM ℕ))) : ¬ ∀ x, F.obj ⟨x⟩ = ⟨2 * x⟩ := by
  intro h
  have e : F.obj ⟨1⟩ = (tM ℕ).tensorObj ⟨1⟩ (F.obj ⟨0⟩) := equivariant F 1 0
  rw [h 1, h 0] at e
  exact absurd (congrArg ThinPt.val e) (by decide)

/-- Between equivariant maps a module transformation exists exactly when they are equal. -/
theorem transformation_iff {A : ModuleTwoCategory (tM G) (ThinPt X)}
    {B : ModuleTwoCategory (tM G) (ThinPt Y)} (F F' : ModuleTwoFunctor A B) :
    Nonempty (ModuleTwoFunctor.Transformation F F') ↔ ∀ x, F.obj x = F'.obj x :=
  ⟨fun ⟨θ⟩ x => (θ.trans.app x).eq, fun h => ⟨
    { trans := tTrans h
      comparison := fun _ _ => tIso _ _
      comparison_naturality := fun _ _ => cell_eq _ _
      assoc_axiom := fun _ _ _ => cell_eq _ _
      unit_axiom := fun _ => cell_eq _ _ }⟩⟩

end MonoidActions

section OrderedSet

open OrderModel

/-- A module 2-functor from the translations to the trivial action sends every object to the image
of `0`: the comparisons `χ` go both ways. -/
theorem translation_to_trivial (F : ModuleTwoFunctor translation trivialAction) (c : ℕ) :
    (F.obj ⟨c⟩).as = (F.obj ⟨0⟩).as := by
  obtain ⟨e, -⟩ := F.χ_isEquivalence (⟨c⟩, ⟨0⟩)
  exact (eq_of_homs e.hom e.inv).symm

/-- The identity of `ℕ` goes one way only, so no module 2-functor from the translations to the
trivial action is the identity on objects. -/
theorem translation_to_trivial_ne_id (F : ModuleTwoFunctor translation trivialAction) :
    ¬ ∀ m, F.obj m = m := fun h => by
  have e := translation_to_trivial F 1
  rw [h ⟨1⟩, h ⟨0⟩] at e
  exact absurd (show (1 : ℕ) = 0 from e) (by decide)

/-- Every constant is a module 2-functor from the translations to the trivial action. -/
theorem exists_constant (n : ℕ) :
    ∃ F : ModuleTwoFunctor translation trivialAction, ∀ m, (F.obj m).as = n :=
  ⟨{ toPseudofunctor := orderFunctor (fun _ => n) fun _ => le_rfl
     χ := orderTrans _ _ fun _ => le_rfl
     χ_isEquivalence := fun _ => ⟨eqEquiv rfl, hom_ext _ _⟩
     ω := fun _ _ _ => orderIso _ _
     ω_naturality := fun _ _ _ => cell_ext _ _
     γ := fun _ => orderIso _ _
     γ_naturality := fun _ => cell_ext _ _
     assoc_axiom := fun _ _ _ _ => cell_ext _ _
     unit_axiom := fun _ _ => cell_ext _ _ }, fun _ => rfl⟩

/-- The translation by `k` is a module 2-functor of the translations to themselves. -/
theorem exists_translation (k : ℕ) :
    ∃ F : ModuleTwoFunctor translation translation, ∀ m, (F.obj m).as = m.as + k :=
  ⟨{ toPseudofunctor := orderFunctor (fun m => m.as + k) fun f => Nat.add_le_add_right (le_of_hom f) k
     χ := orderTrans _ _ fun p => (Nat.add_assoc p.1.pt p.2.as k).ge
     χ_isEquivalence := fun p => ⟨eqEquiv (Nat.add_assoc p.1.pt p.2.as k).symm, hom_ext _ _⟩
     ω := fun _ _ _ => orderIso _ _
     ω_naturality := fun _ _ _ => cell_ext _ _
     γ := fun _ => orderIso _ _
     γ_naturality := fun _ => cell_ext _ _
     assoc_axiom := fun _ _ _ _ => cell_ext _ _
     unit_axiom := fun _ _ => cell_ext _ _ }, fun _ => rfl⟩

end OrderedSet

section Discrete

variable {G A : Type} [AddMonoid G] [AddCommGroup A] {f : G → G → G → G → A}
  {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
  {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}

variable (f hf h₂ h₃) in
/-- The identity of the regular module of `base f`, without `ω` and `γ`. -/
def idData : ModuleTwoFunctorData (ModuleTwoCategory.regular (base f hf h₂ h₃))
    (ModuleTwoCategory.regular (base f hf h₂ h₃)) where
  toPseudofunctor := Pseudofunctor.id _
  χ := transOfEq (fun _ => rfl) (fun _ => rfl) (fun _ => by
      change ((0 : A) + 0) + (0 : A) = (0 : A) + 0; simp)
    fun _ _ => by change ((0 : A) + 0) + (0 : A) = (0 : A) + 0; simp
  χ_isEquivalence := fun _ => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := ⟨rfl⟩) (g := ⟨rfl⟩)
    (isoOf 0) (isoOf 0), rfl⟩

/-- The identity commutes with the squares of the action by zero cells. -/
@[local simp] theorem val_χNat {c c' m m' : DiscDeloop G A} (p : c ⟶ c') (x : m ⟶ m') :
    val A ((idData f hf h₂ h₃).χNat p x).hom = 0 := by
  simp only [ModuleTwoFunctorData.χNat, idData]; rfl

/-- The identity has the same 2-cells. -/
@[local simp] theorem idData_map₂ {x y : DiscDeloop G A} {p q : x ⟶ y} (η : p ⟶ q) :
    (idData f hf h₂ h₃).map₂ η = η := rfl

/-- The identity has trivial unit constraints. -/
@[local simp] theorem val_idData_mapId (x : DiscDeloop G A) :
    val A ((idData f hf h₂ h₃).toPseudofunctor.mapId x).hom = 0 := rfl

/-- The identity has trivial composition constraints. -/
@[local simp] theorem val_idData_mapComp {x y z : DiscDeloop G A} (p : x ⟶ y) (q : y ⟶ z) :
    val A ((idData f hf h₂ h₃).toPseudofunctor.mapComp p q).hom = 0 := rfl

/-- The identity has trivial constraints on composites of three. -/
@[local simp] theorem val_idData_mapComp₃ {x y z t : DiscDeloop G A} (p : x ⟶ y) (q : y ⟶ z)
    (r : z ⟶ t) : val A ((idData f hf h₂ h₃).toPseudofunctor.mapComp₃ p q r).hom = 0 := by
  simp [Pseudofunctor.mapComp₃]

/-- The regular action at two invertible 2-cells has the sum of their values. -/
@[local simp] theorem val_actHomIso {c c' m m' : DiscDeloop G A} {p p' : c ⟶ c'} {q q' : m ⟶ m'}
    (e₁ : p ≅ p') (e₂ : q ≅ q') :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).actHomIso e₁ e₂).hom =
      val A e₁.hom + val A e₂.hom := rfl

/-- The composition comparison of the regular action is `0`. -/
@[local simp] theorem val_actComp {a a' a'' b b' b'' : DiscDeloop G A} (p : a ⟶ a')
    (p' : a' ⟶ a'') (q : b ⟶ b') (q' : b' ⟶ b'') :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).actComp p p' q q').hom = 0 := neg_zero

/-- The associativity squares of the regular action are `0`. -/
@[local simp] theorem val_assocNat {a a' b b' m m' : DiscDeloop G A} (p : a ⟶ a') (q : b ⟶ b')
    (r : m ⟶ m') :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).assocNat p q r).hom = 0 := rfl

/-- The pentagonator of the regular module is that of the monoidal structure. -/
@[local simp] theorem val_pentagonator (a b c m : DiscDeloop G A) :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).pentagonator a b c m).hom =
      f a.pt b.pt c.pt m.pt := rfl

/-- The identity fixes objects. -/
theorem idData_obj (x : DiscDeloop G A) : (idData f hf h₂ h₃).obj x = x := rfl

/-- The regular action is the sum. -/
theorem regular_actObj (x y : DiscDeloop G A) :
    (ModuleTwoCategory.regular (base f hf h₂ h₃)).actObj x y = ⟨x.pt + y.pt⟩ := rfl

/-- The associativity axiom of the identity with cells `ω` says that `ω` is a 3-cocycle: the
pentagonators of the two equal modules cancel. -/
theorem assocAxiom_iff_cocycle (ω : ∀ a b m, (idData f hf h₂ h₃).AssocCell a b m) :
    (idData f hf h₂ h₃).AssocAxiom ω ↔ ∀ a b c m : G,
      (let q := fun x y z => val A (ω ⟨x⟩ ⟨y⟩ ⟨z⟩).hom
       q b c m + q a (b + c) m = q a b (c + m) + q (a + b) c m) := by
  constructor
  · intro H a b c m
    have h := congrArg (val A) (H ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨m⟩)
    simp [bicategoricalComp] at h
    simp only [base_tensorObj, idData_obj, regular_actObj] at h
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp h
  · intro H a b c m
    apply val_injective
    simp [bicategoricalComp]
    simp only [base_tensorObj, idData_obj, regular_actObj]
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp (H a.pt b.pt c.pt m.pt)

/-- The unit squares of the regular action are `0`. -/
@[local simp] theorem val_mu (x y : DiscDeloop G A) :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).mu x y).hom = 0 := by
  exact neg_zero

/-- The unit axiom of the identity says that `ω` at a unit is `γ`. -/
theorem unitAxiom_iff (ω : ∀ a b m, (idData f hf h₂ h₃).AssocCell a b m)
    (γ : ∀ m, (idData f hf h₂ h₃).UnitCell m) :
    (idData f hf h₂ h₃).UnitAxiom ω γ ↔ ∀ a m : G,
      val A (ω ⟨a⟩ ⟨0⟩ ⟨m⟩).hom = val A (γ ⟨m⟩).hom := by
  constructor
  · intro H a m
    have h := congrArg (val A) (H ⟨a⟩ ⟨m⟩)
    simp [bicategoricalComp] at h
    simp only [base_unit] at h
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp h
  · intro H a m
    apply val_injective
    simp [bicategoricalComp]
    simp only [base_unit]
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp (H a.pt m.pt)

/-- So the cells `ω` of a module 2-functor over the identity form a 3-cocycle. -/
theorem ω_cocycle (F : ModuleTwoFunctor (ModuleTwoCategory.regular (base f hf h₂ h₃))
    (ModuleTwoCategory.regular (base f hf h₂ h₃)))
    (hF : F.toModuleTwoFunctorData = idData f hf h₂ h₃) (a b c m : G) :
    let q := fun x y z => val A (F.ω ⟨x⟩ ⟨y⟩ ⟨z⟩).hom
    q b c m + q a (b + c) m = q a b (c + m) + q (a + b) c m := by
  obtain ⟨D, ω, hω, γ, hγ, h, h'⟩ := F
  subst hF
  exact (assocAxiom_iff_cocycle ω).mp h a b c m

/-- And its cell `γ` at `m` is the cell `ω` at `(a, 0, m)`, for every `a`. -/
theorem γ_eq_ω (F : ModuleTwoFunctor (ModuleTwoCategory.regular (base f hf h₂ h₃))
    (ModuleTwoCategory.regular (base f hf h₂ h₃)))
    (hF : F.toModuleTwoFunctorData = idData f hf h₂ h₃) (a m : G) :
    val A (F.γ ⟨m⟩).hom = val A (F.ω ⟨a⟩ ⟨0⟩ ⟨m⟩).hom := by
  obtain ⟨D, ω, hω, γ, hγ, h, h'⟩ := F
  subst hF
  exact ((unitAxiom_iff ω γ).mp h' a m).symm

variable (f hf h₂ h₃) in
/-- The identity with zero cells. -/
def idZero : ModuleTwoFunctor (ModuleTwoCategory.regular (base f hf h₂ h₃))
    (ModuleTwoCategory.regular (base f hf h₂ h₃)) where
  toModuleTwoFunctorData := idData f hf h₂ h₃
  ω _ _ _ := isoOf 0
  ω_naturality := by
    intro a b a' b' m m' p q x
    obtain ⟨rfl⟩ := p; obtain ⟨rfl⟩ := q; obtain ⟨rfl⟩ := x
    apply val_injective
    simp [Pseudofunctor.mapSquare, ActionData.actNat]
  γ _ := isoOf 0
  γ_naturality := by
    intro m m' x
    obtain ⟨rfl⟩ := x
    apply val_injective
    simp [Pseudofunctor.mapSquare, ActionData.unitNat]
    rfl
  assoc_axiom := (assocAxiom_iff_cocycle _).mpr fun _ _ _ _ => rfl
  unit_axiom := (unitAxiom_iff _ _).mpr fun _ _ => rfl

/-- The module 2-functors over the identity are the pairs of a 3-cocycle `q` with values in the
functions of `m` and a function `g` which is `q` with a unit in the middle. -/
theorem discrete_cells_iff (q : G → G → G → A) (g : G → A) :
    (∃ F : ModuleTwoFunctor (ModuleTwoCategory.regular (base f hf h₂ h₃))
        (ModuleTwoCategory.regular (base f hf h₂ h₃)),
      F.toModuleTwoFunctorData = idData f hf h₂ h₃ ∧
        (∀ a b m, val A (F.ω ⟨a⟩ ⟨b⟩ ⟨m⟩).hom = q a b m) ∧ ∀ m, val A (F.γ ⟨m⟩).hom = g m) ↔
      (∀ a b c m, q b c m + q a (b + c) m = q a b (c + m) + q (a + b) c m) ∧
        ∀ a m, q a 0 m = g m := by
  constructor
  · rintro ⟨⟨D, ω, hω, γ, hγ, h, h'⟩, rfl, hq, hg⟩
    refine ⟨fun a b c m => ?_, fun a m => ?_⟩
    · simpa only [hq] using (assocAxiom_iff_cocycle ω).mp h a b c m
    · rw [← hq, ← hg]
      exact (unitAxiom_iff ω γ).mp h' a m
  · rintro ⟨hq, hg⟩
    refine ⟨⟨idData f hf h₂ h₃, fun a b m => isoOf (q a.pt b.pt m.pt), ?_,
      fun m => isoOf (g m.pt), ?_, (assocAxiom_iff_cocycle _).mpr hq,
      (unitAxiom_iff _ _).mpr hg⟩, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
    · intro a b a' b' m m' u v x
      obtain ⟨rfl⟩ := u; obtain ⟨rfl⟩ := v; obtain ⟨rfl⟩ := x
      apply val_injective
      simp [Pseudofunctor.mapSquare, ActionData.actNat]
    · intro m m' x
      obtain ⟨rfl⟩ := x
      apply val_injective
      simp [Pseudofunctor.mapSquare, ActionData.unitNat]
      exact (add_zero _).trans (zero_add _).symm

/-- The squares of `idZero` are zero. -/
@[local simp] theorem val_idZero_χNat {c c' m m' : DiscDeloop G A} (p : c ⟶ c') (x : m ⟶ m') :
    val A ((idZero f hf h₂ h₃).χNat p x).hom = 0 := val_χNat p x

/-- The cells `ω` and `γ` of `idZero` are zero. -/
@[local simp] theorem val_idZero_cells (a b m : DiscDeloop G A) :
    val A ((idZero f hf h₂ h₃).ω a b m).hom = 0 ∧ val A ((idZero f hf h₂ h₃).γ m).hom = 0 :=
  ⟨rfl, rfl⟩

/-- The squares of the identity transformation of `idZero` are zero. -/
@[local simp] theorem val_idZero_naturality {m m' : DiscDeloop G A} (x : m ⟶ m') :
    val A ((𝟙 (idZero f hf h₂ h₃).toPseudofunctor : _ ⟶ _).naturality x).hom = 0 := by
  simp

/-- The unit squares of the regular action are zero. -/
@[local simp] theorem val_unitNat {m m' : DiscDeloop G A} (x : m ⟶ m') :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).unitNat x).hom = 0 := rfl

variable (f hf h₂ h₃) in
/-- The identity transformation with zero comparison. -/
def idZeroTrans : ModuleTwoFunctor.Transformation (idZero f hf h₂ h₃) (idZero f hf h₂ h₃) where
  trans := 𝟙 _
  comparison _ _ := isoOf 0
  comparison_naturality := by
    intro c c' m m' p x
    obtain ⟨rfl⟩ := p; obtain ⟨rfl⟩ := x
    apply val_injective
    simp [ActionData.actNat, pasteNat]
  assoc_axiom _ _ _ := val_injective (by simp [bicategoricalComp])
  unit_axiom _ := val_injective (by simp [bicategoricalComp])

/-- An endomorphism of the identity transformation is a module modification exactly when its
values at `m` and at `c + m` agree. -/
theorem isModuleModification_iff
    (Γ : (idZeroTrans f hf h₂ h₃).trans ⟶ (idZeroTrans f hf h₂ h₃).trans) :
    ModuleTwoFunctor.Transformation.IsModuleModification (θ := idZeroTrans f hf h₂ h₃)
      (θ' := idZeroTrans f hf h₂ h₃) Γ ↔
      ∀ c m : G, val A (Γ.as.app ⟨c + m⟩) = val A (Γ.as.app ⟨m⟩) := by
  constructor
  · intro H c m
    have h := congrArg (val A) (H ⟨c⟩ ⟨m⟩)
    simp [idZeroTrans, idZero, regular_actObj] at h
    exact h.trans (zero_add _)
  · intro H c m
    apply val_injective
    simp [idZeroTrans, idZero, regular_actObj]
    exact (H c.pt m.pt).trans (zero_add _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The comparison `h` of a module transformation over the identity, between two copies of the
identity functor with zero cells, is a cocycle in its first variable and vanishes at the unit. -/
theorem comparison_cocycle
    (θ : ModuleTwoFunctor.Transformation (idZero f hf h₂ h₃) (idZero f hf h₂ h₃))
    (ht : θ.trans = 𝟙 _) (a b m : G) :
    val A (θ.comparison ⟨a + b⟩ ⟨m⟩).hom =
        val A (θ.comparison ⟨a⟩ ⟨b + m⟩).hom + val A (θ.comparison ⟨b⟩ ⟨m⟩).hom ∧
      val A (θ.comparison ⟨0⟩ ⟨m⟩).hom = 0 := by
  have z : ∀ {x y : DiscDeloop G A} (u : x ⟶ y), val A (θ.trans.naturality u).hom = 0 :=
    fun u => by rw [ht]; exact val_idZero_naturality u
  constructor
  · have e := congrArg (val A) (θ.assoc_axiom ⟨a⟩ ⟨b⟩ ⟨m⟩)
    simp only [bicategoricalComp, val_comp, val_whiskerLeft, val_whiskerRight] at e
    simp only [BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, val_comp, val_whiskerLeft, val_whiskerRight] at e
    simp [z, regular_actObj] at e
    exact e.symm
  · have e := congrArg (val A) (θ.unit_axiom ⟨m⟩)
    simp only [bicategoricalComp, val_comp, val_whiskerLeft, val_whiskerRight] at e
    simp only [BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerRightIso_hom, val_comp, val_whiskerRight] at e
    simp [z] at e
    exact e

variable (f hf h₂ h₃) in
/-- A cocycle in its first variable that vanishes at the unit is the comparison of a module
transformation. -/
def cocycleTrans (h : G → G → A) (hh : ∀ a b m, h (a + b) m = h a (b + m) + h b m)
    (hu : ∀ m, h 0 m = 0) :
    ModuleTwoFunctor.Transformation (idZero f hf h₂ h₃) (idZero f hf h₂ h₃) where
  trans := 𝟙 _
  comparison c m := isoOf (h c.pt m.pt)
  comparison_naturality := by
    intro c c' m m' p x
    obtain ⟨rfl⟩ := p; obtain ⟨rfl⟩ := x
    apply val_injective
    simp [ActionData.actNat, pasteNat]
  assoc_axiom a b m := by
    apply val_injective
    simp [bicategoricalComp]
    simp only [regular_actObj, base_tensorObj]
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp (hh a.pt b.pt m.pt).symm
  unit_axiom m := by
    apply val_injective
    simp [bicategoricalComp]
    exact hu m.pt

/-- The comparisons of module transformations over the identity, between two copies of the
identity with zero cells, are exactly the cocycles in the first variable that vanish at the unit. -/
theorem comparison_iff (h : G → G → A) :
    (∃ θ : ModuleTwoFunctor.Transformation (idZero f hf h₂ h₃) (idZero f hf h₂ h₃),
      θ.trans = 𝟙 _ ∧ ∀ c m, val A (θ.comparison ⟨c⟩ ⟨m⟩).hom = h c m) ↔
      (∀ a b m, h (a + b) m = h a (b + m) + h b m) ∧ ∀ m, h 0 m = 0 := by
  refine ⟨fun ⟨θ, ht, hc⟩ => ⟨fun a b m => ?_, fun m => ?_⟩,
    fun ⟨hh, hu⟩ => ⟨cocycleTrans f hf h₂ h₃ h hh hu, rfl, fun _ _ => rfl⟩⟩
  · simpa only [hc] using (comparison_cocycle θ ht a b m).1
  · simpa only [hc] using (comparison_cocycle θ ht 0 0 m).2

/-- An additive function `φ` is the comparison `(c, m) ↦ φ c` of a module transformation. -/
theorem exists_additive_comparison (φ : G →+ A) :
    ∃ θ : ModuleTwoFunctor.Transformation (idZero f hf h₂ h₃) (idZero f hf h₂ h₃),
      θ.trans = 𝟙 _ ∧ ∀ c m, val A (θ.comparison ⟨c⟩ ⟨m⟩).hom = φ c :=
  (comparison_iff fun c _ => φ c).mpr ⟨fun a b _ => map_add φ a b, fun _ => map_zero φ⟩

end Discrete

section Connected

open ConnectedIntegerModel

/-- The identity of the regular module of the connected integers, without `ω` and `γ`. -/
def connectedId : ModuleTwoFunctorData (ModuleTwoCategory.regular kM)
    (ModuleTwoCategory.regular kM) where
  toPseudofunctor := Pseudofunctor.id _
  χ := kχ.hom
  χ_isEquivalence := fun p => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := kχ.hom.app p)
    (g := kχ.inv.app p) (isoOfInt rfl 0) (isoOfInt rfl 0), rfl⟩

/-- In the connected integers any two objects are joined by a 1-morphism, and the cells `ω` and
`γ` of a module 2-functor do not change along it: over the identity they are one integer. -/
theorem connected_cells_iff (q : ℤ → ℤ → ℤ → ℤ) (g : ℤ → ℤ) :
    (∃ F : ModuleTwoFunctor (ModuleTwoCategory.regular kM) (ModuleTwoCategory.regular kM),
      F.toModuleTwoFunctorData = connectedId ∧ (∀ a b m, val (F.ω ⟨a⟩ ⟨b⟩ ⟨m⟩).hom = q a b m) ∧
        ∀ m, val (F.γ ⟨m⟩).hom = g m) ↔
      ∃ k, (∀ a b m, q a b m = k) ∧ ∀ m, g m = k := by
  constructor
  · rintro ⟨⟨D, ω, hω, γ, hγ, h₁, h₂⟩, rfl, hq, hg⟩
    have e (a b m : ℤ) : q a b m = q 0 0 0 := by
      have h : val (ω ⟨0⟩ ⟨0⟩ ⟨0⟩).hom + 0 = 0 + val (ω ⟨a⟩ ⟨b⟩ ⟨m⟩).hom :=
        congrArg val (hω (oneCell ⟨a⟩ ⟨0⟩ 0) (oneCell ⟨b⟩ ⟨0⟩ 0) (oneCell ⟨m⟩ ⟨0⟩ 0))
      rw [← hq, ← hq]
      simpa using h.symm
    have e' (m : ℤ) : g m = g 0 := by
      have h : val (γ ⟨0⟩).hom + 0 = 0 + val (γ ⟨m⟩).hom := congrArg val (hγ (oneCell ⟨m⟩ ⟨0⟩ 0))
      rw [← hg, ← hg]
      simpa using h.symm
    refine ⟨q 0 0 0, e, fun m => ?_⟩
    have h := congrArg val (h₂ ⟨0⟩ ⟨m⟩)
    simp [bicategoricalComp, val_associator] at h
    have h' : val (ω ⟨0⟩ ⟨0⟩ ⟨m⟩).hom + (0 + (0 + ((0 + val (γ ⟨m⟩).inv) + 0))) = 0 := h
    rw [val_inv, hq, hg, e] at h'
    omega
  · rintro ⟨k, hq, hg⟩
    refine ⟨⟨connectedId, fun _ _ _ => isoOfInt rfl k, fun _ _ _ => ?_,
      fun _ => isoOfInt rfl k, fun _ => ?_, fun a b c m => ?_, fun a m => ?_⟩, rfl,
      fun a b m => (hq a b m).symm, fun m => (hg m).symm⟩
    · apply hom₂_ext
      change k + 0 = 0 + k
      omega
    · apply hom₂_ext
      change k + 0 = 0 + k
      omega
    · apply hom₂_ext
      simp [bicategoricalComp, val_associator]
      change (0 : ℤ) + (0 + (k + (0 + (0 + (0 + k + (0 + (0 + 0))))))) =
        0 + (0 + (0 + (k + (k + (0 + 0)))))
      omega
    · apply hom₂_ext
      simp [bicategoricalComp, val_associator]
      change k + (0 + (0 + (0 + -k + 0))) = (0 : ℤ) + (0 + (0 + 0))
      omega

end Connected

/-- Over `ℤ/2` some module transformation has comparison `1` at `(1, 0)`. -/
theorem exists_comparison_ne_zero :
    ∃ θ : ModuleTwoFunctor.Transformation
      (idZero (fun _ _ _ _ : ZMod 2 => (0 : ZMod 2)) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl))
      (idZero (fun _ _ _ _ : ZMod 2 => (0 : ZMod 2)) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl)),
      val (ZMod 2) (θ.comparison ⟨1⟩ ⟨0⟩).hom = 1 :=
  let ⟨θ, _, h⟩ := exists_additive_comparison (AddMonoidHom.id (ZMod 2))
  ⟨θ, h 1 0⟩

section Connected

open ConnectedIntegerModel

variable {x y z t x' y' z' : KObj}

/-- The identity of the connected integers, without `ω` and `γ`. -/
def connectedData : ModuleTwoFunctorData (ModuleTwoCategory.regular kM)
    (ModuleTwoCategory.regular kM) where
  toPseudofunctor := Pseudofunctor.id _
  χ := kχ.hom
  χ_isEquivalence := fun _ => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := oneCell _ _ 0) (g := oneCell _ _ 0) (isoOfInt rfl 0) (isoOfInt rfl 0), rfl⟩

/-- The coherence cells of the connected integers are zero. -/
theorem val_coherence (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) :
    val (α_ f g h).hom = 0 ∧ val (α_ f g h).inv = 0 ∧ val (λ_ f).hom = 0 ∧ val (λ_ f).inv = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The identity commutes with the action by zero cells. -/
theorem val_χ (f : x ⟶ y) (g : x' ⟶ y') :
    val (connectedData.χNat f g).hom = 0 ∧ val (connectedData.χNat f g).inv = 0 := ⟨rfl, rfl⟩

/-- The action adds the values of 2-cells. -/
theorem val_act {f f' : x ⟶ y} {g g' : x' ⟶ y'} (e : f ≅ f') (e' : g ≅ g') :
    val ((ModuleTwoCategory.regular kM).actHomIso e e').hom = val e.hom + val e'.hom := rfl

/-- The action preserves composites by zero cells. -/
theorem val_act_comp (f : x ⟶ y) (g : y ⟶ z) (f' : x' ⟶ y') (g' : y' ⟶ z') :
    val ((ModuleTwoCategory.regular kM).actComp f g f' g').hom = 0 ∧
      val ((ModuleTwoCategory.regular kM).actComp f g f' g').inv = 0 := ⟨rfl, rfl⟩

/-- Every integer gives a module 2-functor over the identity of the connected integers. -/
def constantCells (n : ℤ) : ModuleTwoFunctor (ModuleTwoCategory.regular kM)
    (ModuleTwoCategory.regular kM) where
  toModuleTwoFunctorData := connectedData
  ω _ _ _ := isoOfInt rfl n
  ω_naturality _ _ _ := hom₂_ext (add_comm n 0)
  γ _ := isoOfInt rfl n
  γ_naturality _ := hom₂_ext (add_comm n 0)
  assoc_axiom a b c m := hom₂_ext (by
    simp [bicategoricalComp, val_coherence, val_χ, val_act, val_act_comp]
    show 0 + (n + (0 + n + 0)) = 0 + (0 + (0 + (n + (n + (0 + 0)))))
    omega)
  unit_axiom a m := hom₂_ext (by
    simp [bicategoricalComp, val_coherence, val_χ, val_act, val_act_comp, val_inv]
    show n + (0 + -n + -0) = -0 + (0 + 0)
    omega)

/-- There are no others: `ω` is a modification, and any two objects are joined by a 1-morphism. -/
theorem cells_constant (F : ModuleTwoFunctor (ModuleTwoCategory.regular kM)
    (ModuleTwoCategory.regular kM)) (hF : F.toModuleTwoFunctorData = connectedData) :
    ∃ n, (∀ a b m, val (F.ω a b m).hom = n) ∧ ∀ m, val (F.γ m).hom = n := by
  obtain ⟨D, ω, hω, γ, hγ, h₁, h₂⟩ := F
  subst hF
  let o : KObj := ⟨0⟩
  have e (a b m : KObj) : val (ω a b m).hom = val (ω o o o).hom := by
    have h : val (ω o o o).hom + 0 = 0 + val (ω a b m).hom :=
      congrArg val (hω (oneCell a o 0) (oneCell b o 0) (oneCell m o 0))
    omega
  refine ⟨val (ω o o o).hom, e, fun m => ?_⟩
  have h := congrArg val (h₂ o m)
  simp [bicategoricalComp, val_coherence, val_χ, val_act, val_act_comp, val_inv, e] at h
  have h' : val (ω o o o).hom + (0 + -val (γ m).hom + -0) = -0 + (0 + 0) := h
  show val (γ m).hom = _
  omega

/-- The comparison of a module transformation over the identity is the difference of the two
integers at every pair of objects, as it is a modification too. -/
theorem comparison_constant {n n' : ℤ}
    (θ : ModuleTwoFunctor.Transformation (constantCells n) (constantCells n'))
    (hθ : θ.trans = 𝟙 _) (c m : KObj) : val (θ.comparison c m).hom = n' - n := by
  obtain ⟨η, κ, hκ, h₁, h₂⟩ := θ
  subst hθ
  let o : KObj := ⟨0⟩
  have e (c m : KObj) : val (κ c m).hom = val (κ o o).hom := by
    have h : val (κ o o).hom + 0 = 0 + val (κ c m).hom :=
      congrArg val (hκ (oneCell c o 0) (oneCell m o 0))
    omega
  have h := congrArg val (h₂ o)
  simp [bicategoricalComp, val_coherence, val_inv] at h
  have h' : n + (0 + 0 + val (κ kM.tensorUnit.unit o).hom) = -0 + n' := h
  show val (κ c m).hom = n' - n
  rw [e] at h' ⊢
  omega

end Connected

section TrivialAction

open ConnectedIntegerModel ConnectedTrivial

variable {G A : Type} [AddMonoid G] [AddCommGroup A] {f : G → G → G → G → A}
  {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
  {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}

variable (f hf h₂ h₃) in
/-- The identity of the trivial action of `base f` on the connected integers, with zero cells. -/
def trivialId : ModuleTwoFunctor (trivialAction (base f hf h₂ h₃))
    (trivialAction (base f hf h₂ h₃)) where
  toPseudofunctor := Pseudofunctor.id KObj
  χ := kTrans _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  χ_isEquivalence := fun _ => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := oneCell _ _ 0) (g := oneCell _ _ 0) (isoOfInt rfl 0) (isoOfInt rfl 0), rfl⟩
  ω _ _ _ := isoOfInt rfl 0
  ω_naturality _ _ _ := rfl
  γ _ := isoOfInt rfl 0
  γ_naturality _ := rfl
  assoc_axiom _ _ _ _ := rfl
  unit_axiom _ _ := rfl

/-- The comparisons of module transformations over the identity of the trivial action are the
additive functions on `G`: they do not depend on the object of the module, as a modification is
natural along the 1-morphisms of the module too. -/
theorem trivial_comparison_iff (u : G → KObj → ℤ) :
    (∃ θ : ModuleTwoFunctor.Transformation (trivialId f hf h₂ h₃) (trivialId f hf h₂ h₃),
      θ.trans = 𝟙 _ ∧ ∀ c m, val (θ.comparison ⟨c⟩ m).hom = u c m) ↔
        ∃ φ : G →+ ℤ, ∀ c m, u c m = φ c := by
  constructor
  · rintro ⟨⟨η, κ, hκ, ha, h0⟩, hθ, hu⟩
    subst hθ
    have e (c : G) (m m' : KObj) : u c m = u c m' := by
      have h : u c m' + 0 = 0 + u c m := by
        rw [← hu, ← hu]
        exact congrArg val (hκ (𝟙 (⟨c⟩ : DiscDeloop G A)) (oneCell m m' 0))
      omega
    have hκ' (c : G) : val (κ ⟨c⟩ ⟨0⟩).hom = u c ⟨0⟩ := hu c ⟨0⟩
    refine ⟨⟨⟨fun c => u c ⟨0⟩, ?_⟩, fun a b => ?_⟩, fun c m => e c m _⟩
    · have h : 0 + (0 + (0 + (0 + val (κ ⟨0⟩ ⟨0⟩).hom))) = 0 + (0 + (0 + (0 + 0))) :=
        congrArg val (h0 ⟨0⟩)
      have := hκ' 0
      omega
    · have h : 0 + (0 + (0 + (0 + (val (κ ⟨a⟩ ⟨0⟩).hom + (0 + (0 + (val (κ ⟨b⟩ ⟨0⟩).hom + 0))))))) =
          0 + (0 + (val (κ ⟨a + b⟩ ⟨0⟩).hom + (0 + (0 + (0 + (0 + (0 + 0))))))) :=
        congrArg val (ha ⟨a⟩ ⟨b⟩ ⟨0⟩)
      have := hκ' a
      have := hκ' b
      have := hκ' (a + b)
      show u (a + b) _ = u a _ + u b _
      omega
  · rintro ⟨φ, hφ⟩
    refine ⟨{ trans := 𝟙 _
              comparison := fun c _ => isoOfInt rfl (φ c.pt)
              comparison_naturality := fun {c c' m m'} f x => ?_
              assoc_axiom := fun a b m => hom₂_ext ?_
              unit_axiom := fun m => hom₂_ext ?_ }, rfl, fun c m => (hφ c m).symm⟩
    · obtain ⟨rfl⟩ := f
      exact hom₂_ext (add_comm (φ c.pt) 0)
    · show 0 + (0 + (0 + (0 + (φ a.pt + (0 + (0 + (φ b.pt + 0))))))) =
        0 + (0 + (φ (a.pt + b.pt) + (0 + (0 + (0 + (0 + (0 + 0)))))))
      rw [map_add]
      omega
    · show 0 + (0 + (0 + (0 + φ 0))) = 0 + (0 + (0 + (0 + 0)))
      rw [map_zero]

/-- Over the identity of the trivial action a modification is a module modification only between
transformations with the same comparisons, and then every modification is one. -/
theorem isModuleModification_trivial_iff
    {θ θ' : ModuleTwoFunctor.Transformation (trivialId f hf h₂ h₃) (trivialId f hf h₂ h₃)}
    (Γ : θ.trans ⟶ θ'.trans) :
    ModuleTwoFunctor.Transformation.IsModuleModification Γ ↔
      ∀ c m, val (θ'.comparison c m).hom = val (θ.comparison c m).hom := by
  have e (c : DiscDeloop G A) (m : KObj) :
      val (Γ.as.app m) + val (θ'.comparison c m).hom =
          val (θ.comparison c m).hom + val (Γ.as.app m) ↔
        val (θ'.comparison c m).hom = val (θ.comparison c m).hom := by omega
  exact ⟨fun h c m => (e c m).1 (congrArg val (h c m)), fun h c m => hom₂_ext ((e c m).2 (h c m))⟩

end TrivialAction

end HigherFusion.ModuleTwoFunctorSanity
