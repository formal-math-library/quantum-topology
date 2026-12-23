import Canon.HigherFusion.FusionTwo.ModuleTwoCategory
import Canon.Lemmas.Bicategory.DiscDeloop
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscBase
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinkedPoints
import Canon.Models.ThinMonoidBicat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tests of module 2-categories

The regular module returns the tensor product and the structure cells. The coherence axioms are
evaluated in the bicategories `DiscDeloop G A`, with objects a monoid `G` and 2-cells an abelian
group `A`: there the axioms of a module structure on the regular action of the structure with
pentagonator `f` are the equations of a 4-cochain that trivialises `f`-twisted associativity, so
that they see the pentagonator of the acting monoidal 2-category and the directions of the cells.
On points linked by 1-morphisms the cells of a module structure are the same at all objects.
-/

namespace HigherFusion.ModuleTwoCategorySanity

open CategoryTheory Bicategory DiscDeloop ThinMonoidBicat DiscBase
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe w v u w₁ v₁ u₁

section Regular

variable {C : Type u} [Bicategory.{w, v} C] (MC : MonoidalBicategory C)

/-- The regular module acts by the tensor product, and its associativity and unit 1-morphisms
are the associator and the left unitor. -/
theorem regular_values (a b c : C) :
    (ModuleTwoCategory.regular MC).actObj a b = MC.tensorObj a b ∧
      (ModuleTwoCategory.regular MC).assocApp a b c = MC.assocApp a b c ∧
      (ModuleTwoCategory.regular MC).unitApp c = MC.tensorUnit.lApp c :=
  ⟨rfl, rfl, rfl⟩

/-- The cells of the regular module are the pentagonator and the first two 2-unitors. -/
theorem regular_cells (a b c d : C) :
    (ModuleTwoCategory.regular MC).pentagonator a b c d = MC.pentagonator.app a b c d ∧
      (ModuleTwoCategory.regular MC).lambda a b = MC.twoUnitors.lambda a b ∧
      (ModuleTwoCategory.regular MC).mu a b = MC.twoUnitors.mu a b :=
  ⟨rfl, rfl, rfl⟩

variable {M : Type u₁} [Bicategory.{w₁, v₁} M]

/-- In a module 2-category the unit acts trivially up to equivalence. -/
theorem unit_act_equivalent (X : ModuleTwoCategory MC M) (m : M) :
    Nonempty (Bicategory.Equivalence (X.actObj MC.tensorUnit.unit m) m) :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := X.unit.hom.app m) (g := X.unit.inv.app m)
    ⟨X.unit.unit.hom.as.app m, X.unit.unit.inv.as.app m,
      congrArg (fun t => t.as.app m) X.unit.unit.hom_inv_id,
      congrArg (fun t => t.as.app m) X.unit.unit.inv_hom_id⟩
    ⟨X.unit.counit.hom.as.app m, X.unit.counit.inv.as.app m,
      congrArg (fun t => t.as.app m) X.unit.counit.hom_inv_id,
      congrArg (fun t => t.as.app m) X.unit.counit.inv_hom_id⟩⟩

/-- Acting by a tensor product is equivalent to acting twice. -/
theorem assoc_act_equivalent (X : ModuleTwoCategory MC M) (c d : C) (m : M) :
    Nonempty (Bicategory.Equivalence (X.actObj (MC.tensorObj c d) m)
      (X.actObj c (X.actObj d m))) :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := X.assoc.hom.app ((c, d), m))
    (g := X.assoc.inv.app ((c, d), m))
    ⟨X.assoc.unit.hom.as.app ((c, d), m), X.assoc.unit.inv.as.app ((c, d), m),
      congrArg (fun t => t.as.app ((c, d), m)) X.assoc.unit.hom_inv_id,
      congrArg (fun t => t.as.app ((c, d), m)) X.assoc.unit.inv_hom_id⟩
    ⟨X.assoc.counit.hom.as.app ((c, d), m), X.assoc.counit.inv.as.app ((c, d), m),
      congrArg (fun t => t.as.app ((c, d), m)) X.assoc.counit.hom_inv_id,
      congrArg (fun t => t.as.app ((c, d), m)) X.assoc.counit.inv_hom_id⟩⟩

/-- A bicategory with a module structure whose action is constant at `x₀` has all objects
equivalent to `x₀`. -/
theorem const_action_trivial (X : ModuleTwoCategory MC M) (x₀ : M)
    (h : ∀ c m, X.actObj c m = x₀) (m : M) : Nonempty (Bicategory.Equivalence x₀ m) :=
  h MC.tensorUnit.unit m ▸ unit_act_equivalent MC X m

end Regular

section Discrete

variable {G A : Type} [AddMonoid G] [AddCommGroup A]

variable {f : G → G → G → G → A}
  {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
  {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}

/-- The action data of the regular module of `base f`. -/
abbrev regularData (f : G → G → G → G → A)
    (hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e)
    (h₂ : ∀ a c d : G, f a 0 c d = 0) (h₃ : ∀ a b d : G, f a b 0 d = 0) :
    ActionData (base f hf h₂ h₃) (DiscDeloop G A) :=
  (ModuleTwoCategory.regular (base f hf h₂ h₃)).toActionData

/-- The regular action of `base f` is the sum. -/
theorem base_actObj (x y : DiscDeloop G A) :
    (regularData f hf h₂ h₃).actObj x y = ⟨x.pt + y.pt⟩ := rfl

/-- The regular action at two invertible 2-cells has the sum of their values. -/
@[local simp] theorem val_actHomIso {c c' m m' : DiscDeloop G A} {p p' : c ⟶ c'} {q q' : m ⟶ m'}
    (e₁ : p ≅ p') (e₂ : q ≅ q') :
    val A ((regularData f hf h₂ h₃).actHomIso e₁ e₂).hom = val A e₁.hom + val A e₂.hom := rfl

/-- The composition comparison of the regular action is `0`. -/
@[local simp] theorem val_actComp {a a' a'' b b' b'' : DiscDeloop G A} (p : a ⟶ a') (p' : a' ⟶ a'')
    (q : b ⟶ b') (q' : b' ⟶ b'') :
    val A ((regularData f hf h₂ h₃).actComp p p' q q').hom = 0 := neg_zero

/-- The unit comparison of the regular action is `0`. -/
@[local simp] theorem val_actIdIso (x y : DiscDeloop G A) :
    val A ((regularData f hf h₂ h₃).actIdIso x y).hom = 0 := rfl

/-- The associativity squares of the regular action are `0`. -/
@[local simp] theorem val_assocNat {a a' b b' m m' : DiscDeloop G A} (p : a ⟶ a') (q : b ⟶ b')
    (r : m ⟶ m') : val A ((regularData f hf h₂ h₃).assocNat p q r).hom = 0 := rfl

/-- The regular action at two pentagon-shaped 2-cells has the sum of their values. -/
@[local simp] theorem val_actIso3 {a b c d b' x y z t y' : DiscDeloop G A} {f₁ : a ⟶ b}
    {f₂ : b ⟶ c} {f₃ : c ⟶ d} {f₁' : a ⟶ b'} {f₂' : b' ⟶ d} {g₁ : x ⟶ y} {g₂ : y ⟶ z}
    {g₃ : z ⟶ t} {g₁' : x ⟶ y'} {g₂' : y' ⟶ t} (e₁ : f₁ ≫ f₂ ≫ f₃ ≅ f₁' ≫ f₂')
    (e₂ : g₁ ≫ g₂ ≫ g₃ ≅ g₁' ≫ g₂') :
    val A ((regularData f hf h₂ h₃).actIso3 e₁ e₂).hom = val A e₁.hom + val A e₂.hom := by
  simp only [ActionData.actIso3, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, val_comp,
    val_whiskerLeft, val_inv, val_actComp, val_actHomIso, neg_zero, zero_add, add_zero]

/-- With pentagon cells `q` the associahedron equation of the regular action is the twisted cocycle
equation: `q` five times, the pentagonator `f` of the acting category once. -/
theorem associahedron_iff_twisted
    (π : ∀ a b c m, (regularData f hf h₂ h₃).PentagonCell a b c m) :
    (regularData f hf h₂ h₃).Associahedron π ↔ ∀ a b c d m : G,
      (let q := fun x y z w => val A (π ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨w⟩).hom
       q b c d m + q a (b + c) d m + q a b c (d + m) =
        f a b c d + q a b (c + d) m + q (a + b) c d m) := by
  constructor
  · intro H a b c d m
    have h := congrArg (val A) (H ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨m⟩)
    simp [bicategoricalComp] at h
    simp only [base_tensorObj, base_actObj] at h
    exact ((eq_iff_eq_of_sub_eq_sub (by abel)).mp h).symm
  · intro H a b c d m
    apply val_injective
    simp [bicategoricalComp]
    simp only [base_tensorObj, base_actObj]
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp (H a.pt b.pt c.pt d.pt m.pt).symm

/-- The unit equation at `(a, I, c, m)` on the regular action: the pentagon cell and the left cell
add up to the middle cell at `(a, c + m)`. -/
theorem unitPrism₂_iff_regular (π : ∀ a b c m, (regularData f hf h₂ h₃).PentagonCell a b c m)
    (lam : ∀ c m, (regularData f hf h₂ h₃).LambdaCell c m)
    (μ : ∀ c m, (regularData f hf h₂ h₃).MuCell c m) :
    (regularData f hf h₂ h₃).UnitPrism₂ π lam μ ↔ ∀ a c m : G,
      val A (π ⟨a⟩ ⟨0⟩ ⟨c⟩ ⟨m⟩).hom + val A (lam ⟨c⟩ ⟨m⟩).hom =
        val A (μ ⟨a⟩ ⟨c + m⟩).hom := by
  constructor
  · intro H a c m
    have h := congrArg (val A) (H ⟨a⟩ ⟨c⟩ ⟨m⟩)
    simp [bicategoricalComp] at h
    simp only [base_tensorObj, base_actObj, base_unit] at h
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp h
  · intro H a c m
    apply val_injective
    simp [bicategoricalComp]
    simp only [base_tensorObj, base_actObj, base_unit]
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp (H a.pt c.pt m.pt)

/-- The unit equation at `(a, b, I, m)` on the regular action: the pentagon cell and the middle
cell at `(b, m)` add up to the middle cell at `(a + b, m)`. -/
theorem unitPrism₃_iff_regular (π : ∀ a b c m, (regularData f hf h₂ h₃).PentagonCell a b c m)
    (μ : ∀ c m, (regularData f hf h₂ h₃).MuCell c m) :
    (regularData f hf h₂ h₃).UnitPrism₃ π μ ↔ ∀ a b m : G,
      val A (π ⟨a⟩ ⟨b⟩ ⟨0⟩ ⟨m⟩).hom + val A (μ ⟨b⟩ ⟨m⟩).hom =
        val A (μ ⟨a + b⟩ ⟨m⟩).hom := by
  constructor
  · intro H a b m
    have h := congrArg (val A) (H ⟨a⟩ ⟨b⟩ ⟨m⟩)
    simp [bicategoricalComp] at h
    simp only [base_tensorObj, base_actObj, base_unit] at h
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp h
  · intro H a b m
    apply val_injective
    simp [bicategoricalComp]
    simp only [base_tensorObj, base_actObj, base_unit]
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp (H a.pt b.pt m.pt)

end Discrete

/-- On the regular action of the twisted structure `cup` no module structure has trivial
pentagonator: the axiom sees the pentagonator of the acting category. -/
theorem no_untwisted_module (X : ModuleTwoCategory cup (DiscDeloop (ZMod 2) (ZMod 2)))
    (hX : X.toActionData = (ModuleTwoCategory.regular cup).toActionData) :
    ¬ ∀ a b c d, val (ZMod 2) (X.pentagonator a b c d).hom = 0 := by
  obtain ⟨D, π, hπ, l, hl, μ, hμ, H, H₂, H₃⟩ := X
  subst hX
  intro h
  have h1 := (associahedron_iff_twisted π).mp H 1 1 1 1 0
  simp only [h] at h1
  exact absurd h1 (by decide)

section Discrete

variable {G A : Type} [AddMonoid G] [AddCommGroup A] {f : G → G → G → G → A}
  {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
  {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}
  (S : ModuleTwoCategory (base f hf h₂ h₃) (DiscDeloop G A))
  (hS : S.toActionData = (ModuleTwoCategory.regular (base f hf h₂ h₃)).toActionData)

include hS

/-- In every module structure on the regular action the left triangle cell differs from the middle
one by the pentagonator at the unit. -/
theorem val_pentagonator_add_lambda (a c m : G) :
    val A (S.pentagonator ⟨a⟩ ⟨0⟩ ⟨c⟩ ⟨m⟩).hom + val A (S.lambda ⟨c⟩ ⟨m⟩).hom =
      val A (S.mu ⟨a⟩ ⟨c + m⟩).hom := by
  obtain ⟨D, π, hπ, l, hl, μ, hμ, H, H₂, H₃⟩ := S
  subst hS
  exact (unitPrism₂_iff_regular π l μ).mp H₂ a c m

/-- In every module structure on the regular action the pentagonator at the unit says how the middle
triangle cell changes with its first argument. -/
theorem val_pentagonator_add_mu (a b m : G) :
    val A (S.pentagonator ⟨a⟩ ⟨b⟩ ⟨0⟩ ⟨m⟩).hom + val A (S.mu ⟨b⟩ ⟨m⟩).hom =
      val A (S.mu ⟨a + b⟩ ⟨m⟩).hom := by
  obtain ⟨D, π, hπ, l, hl, μ, hμ, H, H₂, H₃⟩ := S
  subst hS
  exact (unitPrism₃_iff_regular π μ).mp H₃ a b m

end Discrete

/-- The pentagonator of a module with trivial triangles on the regular action of `base 0` vanishes
whenever its second argument is the unit. -/
theorem pentagonator_unit_eq_zero
    (π : ∀ a b c m, (regularData (G := ZMod 2) (A := ZMod 2) 0 (by simp) (by simp)
      (by simp)).PentagonCell a b c m)
    (h : (regularData (G := ZMod 2) (A := ZMod 2) 0 (by simp) (by simp) (by simp)).UnitPrism₂ π
      (fun _ _ => isoOf 0) fun _ _ => isoOf 0) (a c m : ZMod 2) :
    val (ZMod 2) (π ⟨a⟩ ⟨0⟩ ⟨c⟩ ⟨m⟩).hom = 0 := by
  simpa using (unitPrism₂_iff_regular π _ _).mp h a c m

/-- The pentagonator of a module with trivial triangles on the regular action of `base 0` vanishes
whenever its third argument is the unit. -/
theorem pentagonator_unit_eq_zero'
    (π : ∀ a b c m, (regularData (G := ZMod 2) (A := ZMod 2) 0 (by simp) (by simp)
      (by simp)).PentagonCell a b c m)
    (h : (regularData (G := ZMod 2) (A := ZMod 2) 0 (by simp) (by simp) (by simp)).UnitPrism₃ π
      fun _ _ => isoOf 0) (a b m : ZMod 2) :
    val (ZMod 2) (π ⟨a⟩ ⟨b⟩ ⟨0⟩ ⟨m⟩).hom = 0 := by
  simpa using (unitPrism₃_iff_regular π _).mp h a b m

section MonoidActions

open ThinMonoidBicat

variable {G : Type} [AddMonoid G] {X : Type}

/-- A module 2-category over a monoid, on a set, is an action of the monoid: the associativity
and unit 1-morphisms are the two laws. -/
theorem action_laws (S : ModuleTwoCategory (tM G) (ThinPt X)) (a b : G) (x : X) :
    (S.actObj ⟨a + b⟩ ⟨x⟩ = S.actObj ⟨a⟩ (S.actObj ⟨b⟩ ⟨x⟩)) ∧ S.actObj ⟨0⟩ ⟨x⟩ = ⟨x⟩ :=
  ⟨(S.assocApp ⟨a⟩ ⟨b⟩ ⟨x⟩).eq, (S.unitApp ⟨x⟩).eq⟩

/-- An action of a monoid on a set is a module 2-category. -/
def ofAction (φ : G → X → X) (h : ∀ a b x, φ (a + b) x = φ a (φ b x))
    (h₀ : ∀ x, φ 0 x = x) : ModuleTwoCategory (tM G) (ThinPt X) where
  act :=
    { obj := fun p => ⟨φ p.1.val p.2.val⟩
      map := fun f => ⟨by rw [f.1.eq, f.2.eq]⟩
      map₂ := fun _ => PUnit.unit
      mapId := fun _ => tIso _ _
      mapComp := fun _ _ => tIso _ _ }
  assoc := tEquiv _ _ fun p => ThinPt.ext (h _ _ p.2.val)
  unit := tEquiv _ _ fun p => ThinPt.ext (h₀ p.val)
  pentagonator _ _ _ _ := tIso _ _
  pentagonator_naturality _ _ _ _ := rfl
  lambda _ _ := tIso _ _
  lambda_naturality _ _ := rfl
  mu _ _ := tIso _ _
  mu_naturality _ _ := rfl
  associahedron _ _ _ _ _ := cell_eq _ _
  unitPrism₂ _ _ _ := cell_eq _ _
  unitPrism₃ _ _ _ := cell_eq _ _

/-- On a set the data of an action in dimensions up to one are already an action of the monoid:
a map `φ` underlies such data exactly when it satisfies the two laws. -/
theorem exists_actionData_iff (φ : G → X → X) :
    (∃ S : ActionData (tM G) (ThinPt X), ∀ a x, S.actObj ⟨a⟩ ⟨x⟩ = ⟨φ a x⟩) ↔
      (∀ a b x, φ (a + b) x = φ a (φ b x)) ∧ ∀ x, φ 0 x = x := by
  refine ⟨fun ⟨S, h⟩ => ⟨fun a b x => ?_, fun x => ?_⟩,
    fun h => ⟨(ofAction φ h.1 h.2).toActionData, fun _ _ => rfl⟩⟩
  · have e := (S.assocApp ⟨a⟩ ⟨b⟩ ⟨x⟩).eq
    rw [h b x, h a] at e
    exact congrArg ThinPt.val ((h (a + b) x).symm.trans e)
  · exact congrArg ThinPt.val ((h 0 x).symm.trans (S.unitApp ⟨x⟩).eq)

/-- The action of `ℕ` on `ℕ` by translation is a module in which `1` moves `0` to `1`. -/
theorem translation_value :
    ((ofAction (G := ℕ) (fun a x => a + x) Nat.add_assoc Nat.zero_add).actObj ⟨1⟩ ⟨0⟩).val = 1 :=
  rfl

/-- The constant map `(a, x) ↦ 0` on `ℕ` underlies no module: the unit must act trivially. -/
theorem no_constant_action (S : ModuleTwoCategory (tM ℕ) (ThinPt ℕ)) :
    ¬ ∀ p q, S.actObj p q = ⟨0⟩ := by
  intro h
  have := congrArg ThinPt.val ((h ⟨0⟩ ⟨1⟩).symm.trans (action_laws S 0 0 1).2)
  exact absurd this (by decide)

end MonoidActions

end HigherFusion.ModuleTwoCategorySanity

namespace HigherFusion.ModuleTwoCategorySanity

open CategoryTheory Bicategory OrdDeloop LinkedModel
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

variable (r : Points → Points)

/-- The action on two linked points by the map `r`. -/
abbrev linkedData : ActionData LinkedModel.base (OrdDeloop Points ℤ) :=
  ⟨act r, assoc r, unit r⟩

/-- The action by `r` keeps a 2-cell of the points. -/
@[local simp] theorem val_linked_actHomIso {c c' : OrdDeloop ℕ ℤ} {m m' : OrdDeloop Points ℤ}
    {p p' : c ⟶ c'} {q q' : m ⟶ m'} (e₁ : p ≅ p') (e₂ : q ≅ q') :
    val ℤ ((linkedData r).actHomIso e₁ e₂).hom = val ℤ e₂.hom := rfl

/-- The composition comparison of the action by `r` is `0`. -/
@[local simp] theorem val_linked_actComp {a a' a'' : OrdDeloop ℕ ℤ} {b b' b'' : OrdDeloop Points ℤ}
    (p : a ⟶ a') (p' : a' ⟶ a'') (q : b ⟶ b') (q' : b' ⟶ b'') :
    val ℤ ((linkedData r).actComp p p' q q').hom = 0 := rfl

/-- The associativity squares of the action by `r` are `0`. -/
@[local simp] theorem val_linked_assocNat {a a' b b' : OrdDeloop ℕ ℤ} {m m' : OrdDeloop Points ℤ}
    (p : a ⟶ a') (q : b ⟶ b') (s : m ⟶ m') : val ℤ ((linkedData r).assocNat p q s).hom = 0 := rfl

/-- The unit squares of the action by `r` are `0`. -/
@[local simp] theorem val_linked_unitNat {m m' : OrdDeloop Points ℤ} (s : m ⟶ m') :
    val ℤ ((linkedData r).unitNat s).hom = 0 := rfl

variable {r} (S : ModuleTwoCategory LinkedModel.base (OrdDeloop Points ℤ))
  (hS : S.toActionData = linkedData r)

include hS

/-- The pentagonator of a module structure on linked points is the same at all objects. -/
theorem val_pentagonator_linked (a b c : OrdDeloop ℕ ℤ) (m m' : OrdDeloop Points ℤ) :
    val ℤ (S.pentagonator a b c m).hom = val ℤ (S.pentagonator ⟨0⟩ ⟨0⟩ ⟨0⟩ m').hom := by
  obtain ⟨D, π, hπ, l, hl, μ, hμ, H, H₂, H₃⟩ := S
  subst hS
  have h := congrArg (val ℤ) (hπ (homOfLE (Nat.zero_le a.pt)) (homOfLE (Nat.zero_le b.pt))
    (homOfLE (Nat.zero_le c.pt)) (homOfLE (LinkedModel.le m'.pt m.pt)))
  simpa [ActionData.pentagonTargetNat, ActionData.pentagonSourceNat, ActionData.actNat] using h

/-- The left triangle cell of a module structure on linked points is the same at all objects. -/
theorem val_lambda_linked (c : OrdDeloop ℕ ℤ) (m m' : OrdDeloop Points ℤ) :
    val ℤ (S.lambda c m).hom = val ℤ (S.lambda ⟨0⟩ m').hom := by
  obtain ⟨D, π, hπ, l, hl, μ, hμ, H, H₂, H₃⟩ := S
  subst hS
  have h := congrArg (val ℤ) (hl (homOfLE (Nat.zero_le c.pt))
    (homOfLE (LinkedModel.le m'.pt m.pt)))
  simpa [ActionData.actNat] using h

/-- The middle triangle cell of a module structure on linked points is the same at all objects. -/
theorem val_mu_linked (c : OrdDeloop ℕ ℤ) (m m' : OrdDeloop Points ℤ) :
    val ℤ (S.mu c m).hom = val ℤ (S.mu ⟨0⟩ m').hom := by
  obtain ⟨D, π, hπ, l, hl, μ, hμ, H, H₂, H₃⟩ := S
  subst hS
  have h := congrArg (val ℤ) (hμ (homOfLE (Nat.zero_le c.pt))
    (homOfLE (LinkedModel.le m'.pt m.pt)))
  simpa [ActionData.actNat] using h

end HigherFusion.ModuleTwoCategorySanity
