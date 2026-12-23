import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.PairingDescent
import Mathlib.CategoryTheory.Category.ULift

/-!
# The category of the cylinder over a category

The cylinder on the nerve of a category receives the nerve of the category `B × (0 ≤ 1)`, with
homs in the universe of `B`.  Followed by the projection to the cone it takes the arrows over `0`
to the degenerate edge at the apex, those over `1` to the base and the others to the cylinder.

## Main definitions and results

* `InfinityCat.ConeIndex`, with `ConeIndex.base`, `ConeIndex.leg`.
* `InfinityCat.ConeIndex.toCone`, with its edges.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace InfinityCat

variable (B : Type (u + 1)) [Category.{0} B]

/-- The category of the cylinder on `B`. -/
abbrev ConeIndex : Type (u + 1) :=
  B × ULift.{u + 1} (Fin 2)

namespace ConeIndex

variable {B}

/-- An object over the start. -/
abbrev start (a : B) : ConeIndex B := (a, ⟨0⟩)

/-- An object over the end. -/
abbrev finish (a : B) : ConeIndex B := (a, ⟨1⟩)

/-- An arrow over the start. -/
def startHom {a b : B} (θ : a ⟶ b) : start a ⟶ start b := (θ, 𝟙 _)

/-- An arrow over the end. -/
def base {a b : B} (θ : a ⟶ b) : finish a ⟶ finish b := (θ, 𝟙 _)

/-- An arrow from the start to the end. -/
def leg {a b : B} (θ : a ⟶ b) : start a ⟶ finish b :=
  (θ, homOfLE (show (⟨0⟩ : ULift.{u + 1} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le _))

/-- A leg is an arrow over the start followed by the leg of an identity. -/
theorem startHom_comp_leg {a b : B} (θ : a ⟶ b) : startHom θ ≫ leg (𝟙 b) = leg θ :=
  Prod.ext (Category.comp_id θ) (Subsingleton.elim _ _)

/-- A leg followed by an arrow over the end is a leg. -/
theorem leg_comp_base {a b c : B} (θ : a ⟶ b) (θ' : b ⟶ c) : leg θ ≫ base θ' = leg (θ ≫ θ') :=
  Prod.ext rfl (Subsingleton.elim _ _)

/-- Arrows over the end compose. -/
theorem base_comp {a b c : B} (θ : a ⟶ b) (θ' : b ⟶ c) : base θ ≫ base θ' = base (θ ≫ θ') :=
  Prod.ext rfl (Subsingleton.elim _ _)

variable (B)

/-- The map of nerves to the cylinder. -/
def toCylinder : (nerve (ConeIndex B) : SSet.{u + 1}) ⟶ nerve B ⊗ Δ[1] where
  app n := ↾fun x => (x ⋙ CategoryTheory.Prod.fst B (ULift.{u + 1} (Fin 2)),
    (stdSimplex.isoNerve.{u + 1} 1).inv.app n (x ⋙ CategoryTheory.Prod.snd B _))
  naturality _ _ f := by
    ext x
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_)
    rfl

/-- The map of nerves to the cone. -/
def toCone : (nerve (ConeIndex B) : SSet.{u + 1}) ⟶ cylinderCone (nerve B : SSet.{u + 1}) :=
  toCylinder B ≫ pushout.inr _ _

variable {B}

/-- An object over the end goes to the base. -/
theorem toCone_finish (a : B) : (toCone B).app (op ⦋0⦌) (nerveEquiv.symm (finish a)) =
    (cylinderCone.base (nerve B : SSet.{u + 1})).app (op ⦋0⦌) (nerveEquiv.symm a) :=
  congrArg ((pushout.inr _ _ : _ ⟶ cylinderCone (nerve B : SSet.{u + 1})).app _)
    (Prod.ext (ComposableArrows.ext₀ rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl))

/-- An arrow over the end goes to the base. -/
theorem toCone_base {a b : B} (θ : a ⟶ b) :
    (toCone B).app (op ⦋1⦌) (nerve.edgeMk (base θ)).edge =
      (cylinderCone.base (nerve B : SSet.{u + 1})).app (op ⦋1⦌) (nerve.edgeMk θ).edge :=
  congrArg ((pushout.inr _ _ : _ ⟶ cylinderCone (nerve B : SSet.{u + 1})).app _)
    (Prod.ext (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))

/-- The leg of an identity goes to the component of the cylinder. -/
theorem toCone_leg {E : SSet.{u + 1}} (c : cylinderCone (nerve B : SSet.{u + 1}) ⟶ E)
    {f g : (nerve B : SSet.{u + 1}) ⟶ E} (h₀ : ι₀ ≫ pushout.inr _ _ ≫ c = f)
    (h₁ : ι₁ ≫ pushout.inr _ _ ≫ c = g) (a : B) :
    (toCone B ≫ c).app (op ⦋1⦌) (nerve.edgeMk (leg (𝟙 a))).edge =
      (MapEdge.component (pushout.inr _ _ ≫ c) h₀ h₁ (nerveEquiv.symm a)).edge := by
  refine congrArg ((pushout.inr _ _ ≫ c).app (op ⦋1⦌)) (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun i => ?_))
  · refine Eq.trans ?_ (InfinityCat.const_app_one (A := (Δ[1] : SSet.{u + 1}))
      (K := (nerve B : SSet.{u + 1})) _ (SSet.yonedaEquiv (𝟙 _))).symm
    refine Eq.trans ?_ (mk₁_id_eq (nerveEquiv.symm a))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · fin_cases i <;> rfl

/-- Arrows over the start go to the degenerate edge at the apex. -/
theorem toCone_startHom {a b : B} (θ : a ⟶ b) :
    (toCone B).app (op ⦋1⦌) (nerve.edgeMk (startHom θ)).edge =
      (cylinderCone (nerve B : SSet.{u + 1})).σ 0
        ((toCone B).app (op ⦋0⦌) (nerveEquiv.symm (start a))) := by
  have h : ∀ (n : SimplexCategoryᵒᵖ) (x : (nerve B : SSet.{u + 1}).obj n),
      (pushout.inr _ _ : _ ⟶ cylinderCone (nerve B : SSet.{u + 1})).app n ((ι₀ : _ ⟶ _).app n x) =
        (pushout.inl _ _ : _ ⟶ cylinderCone (nerve B : SSet.{u + 1})).app n
          ((stdSimplex.isTerminalObj₀.from _).app n x) := fun n x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.condition
      (f := stdSimplex.isTerminalObj₀.from (nerve B : SSet.{u + 1})) (g := ι₀)) n) x).symm
  have h₁ : (toCylinder B).app (op ⦋1⦌) (nerve.edgeMk (startHom θ)).edge =
      (ι₀ : (nerve B : SSet.{u + 1}) ⟶ _).app (op ⦋1⦌) (nerve.edgeMk θ).edge :=
    Prod.ext (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  have h₀ : (toCylinder B).app (op ⦋0⦌) (nerveEquiv.symm (start a)) =
      (ι₀ : (nerve B : SSet.{u + 1}) ⟶ _).app (op ⦋0⦌) (nerveEquiv.symm a) :=
    Prod.ext (ComposableArrows.ext₀ rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl)
  show (pushout.inr _ _ : _ ⟶ cylinderCone (nerve B : SSet.{u + 1})).app _
      ((toCylinder B).app _ _) = _
  rw [h₁, h]
  refine Eq.trans ?_ (congrArg _ ((congrArg
    ((pushout.inr _ _ : _ ⟶ cylinderCone (nerve B : SSet.{u + 1})).app _) h₀).trans (h _ _)).symm)
  refine Eq.trans ?_ (σ_naturality_apply _ 0 _)
  exact congrArg _ (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)

variable (B)

/-- The map of nerves of the objects over the end. -/
def finishMap : (nerve B : SSet.{u + 1}) ⟶ nerve (ConeIndex B) where
  app _ := ↾fun x => x ⋙ Prod.sectL B (⟨1⟩ : ULift.{u + 1} (Fin 2))
  naturality _ _ _ := rfl

variable {B}

/-- Its vertices. -/
theorem finishMap_app_vertex (a : B) :
    (finishMap B).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (finish a) :=
  ComposableArrows.ext₀ rfl

/-- Its edges. -/
theorem finishMap_app_edge {a b : B} (θ : a ⟶ b) :
    (finishMap B).app (op ⦋1⦌) (nerve.edgeMk θ).edge = (nerve.edgeMk (base θ)).edge :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (B)

/-- The objects over the end go to the base. -/
theorem finishMap_comp_toCone :
    finishMap B ≫ toCone B = cylinderCone.base (nerve B : SSet.{u + 1}) := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · ext n x
    rfl
  · ext n x
    exact SSet.stdSimplex.ext _ _ fun _ => rfl

variable {B}

/-- The objects over the start go to the apex. -/
theorem toCone_start (a : B) : (toCone B).app (op ⦋0⦌) (nerveEquiv.symm (start a)) =
    cylinderCone.apex (nerve B : SSet.{u + 1}) := by
  have h : (toCylinder B).app (op ⦋0⦌) (nerveEquiv.symm (start a)) =
      (ι₀ : (nerve B : SSet.{u + 1}) ⟶ _).app (op ⦋0⦌) (nerveEquiv.symm a) :=
    Prod.ext (ComposableArrows.ext₀ rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl)
  refine (congrArg ((pushout.inr _ _ : _ ⟶ cylinderCone (nerve B : SSet.{u + 1})).app _) h).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.condition
    (f := stdSimplex.isTerminalObj₀.from (nerve B : SSet.{u + 1})) (g := ι₀)) (op ⦋0⦌))
      (nerveEquiv.symm a)).symm.trans ?_
  exact congrArg ((pushout.inl _ _ : _ ⟶ cylinderCone (nerve B : SSet.{u + 1})).app _)
    (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)

end ConeIndex

end InfinityCat

end
