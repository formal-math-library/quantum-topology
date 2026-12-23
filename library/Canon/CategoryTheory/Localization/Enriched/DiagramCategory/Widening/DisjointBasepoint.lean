import Canon.CategoryTheory.Localization.Enriched.DiagramCategory
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.SetTheory.Cardinal.Finite

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace DisjointBasepointWidening

/-- The cartesian monoidal structure on finite sets given by their chosen finite products. -/
@[instance_reducible]
noncomputable def fintypeCatCartesian : CartesianMonoidalCategory FintypeCat.{0} :=
  .ofHasFiniteProducts

attribute [local instance] fintypeCatCartesian

/-- The unit of the cartesian monoidal structure on finite sets, a terminal object, has exactly
one element. -/
theorem card_tensorUnit : Nat.card (𝟙_ FintypeCat.{0} : FintypeCat.{0}) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨toUnit (FintypeCat.of PUnit.{1}) PUnit.unit⟩⟩
  have h := toUnit_unique
    (FintypeCat.homMk (fun _ => a) : FintypeCat.of PUnit.{1} ⟶ 𝟙_ FintypeCat.{0})
    (FintypeCat.homMk (fun _ => b))
  exact ConcreteCategory.congr_hom h PUnit.unit

/-- The disjoint-basepoint functor evaluated on finite sets: `X₊ = X ⨿ *` has exactly one element
more than the finite set `X`. -/
theorem card_disjointBasepoint_obj (X : FintypeCat.{0}) :
    Nat.card ((disjointBasepoint FintypeCat.{0}).obj X).right = Nat.card X + 1 := by
  have e : ((disjointBasepoint FintypeCat.{0}).obj X).right ≃
      (X ⊕ (𝟙_ FintypeCat.{0} : FintypeCat.{0})) :=
    ((PreservesColimitPair.iso FintypeCat.incl X (𝟙_ FintypeCat.{0})).symm ≪≫
      Types.binaryCoproductIso _ _).toEquiv
  rw [Nat.card_congr e, Nat.card_sum, card_tensorUnit]

/-- The category of finite sets is not complete, a hypothesis of the source that the declaration
drops: a product of countably many copies of the two-point set would be a finite set receiving an
injection from the infinite set of all maps `ℕ → Bool`. -/
theorem not_hasLimits_fintypeCat : ¬ HasLimits FintypeCat.{0} := by
  intro _
  let B : ℕ → FintypeCat.{0} := fun _ => FintypeCat.of Bool
  let T : FintypeCat.{0} := FintypeCat.of PUnit.{1}
  let g : (ℕ → Bool) → (∏ᶜ B : FintypeCat.{0}) := fun f =>
    (Pi.lift (fun n => (FintypeCat.homMk (fun _ => f n) : T ⟶ B n)) : T ⟶ ∏ᶜ B) PUnit.unit
  have hg : Function.Injective g := by
    intro f f' h
    funext n
    have h' := congrArg (fun x => (Pi.π B n) x) h
    simp only [g, ← FintypeCat.comp_apply, Pi.lift_π, FintypeCat.homMk_apply] at h'
    exact h'
  have : Finite (ℕ → Bool) := Finite.of_injective g hg
  exact not_finite (ℕ → Bool)

/-- The category of finite sets is not cocomplete, a hypothesis of the source that the declaration
drops: in a coproduct of countably many one-point sets the countably many coprojected points are
pairwise distinct, which no finite set allows. -/
theorem not_hasColimits_fintypeCat : ¬ HasColimits FintypeCat.{0} := by
  intro _
  let P : ℕ → FintypeCat.{0} := fun _ => FintypeCat.of PUnit.{1}
  let g : ℕ → (∐ P : FintypeCat.{0}) := fun n => (Sigma.ι P n) PUnit.unit
  have hg : Function.Injective g := by
    intro n m h
    let χ : ∐ P ⟶ FintypeCat.of Bool :=
      Sigma.desc (fun k => (FintypeCat.homMk (fun _ => decide (k = n)) : P k ⟶ _))
    have hχ (k : ℕ) : χ ((Sigma.ι P k) PUnit.unit) = decide (k = n) := by
      have hk := ConcreteCategory.congr_hom (Sigma.ι_desc
        (fun k => (FintypeCat.homMk (fun _ => decide (k = n)) : P k ⟶ FintypeCat.of Bool)) k)
        PUnit.unit
      exact hk
    have h' : χ (g n) = χ (g m) := congrArg (fun x => χ x) h
    have h'' : decide (m = n) = true :=
      (hχ m).symm.trans (h'.symm.trans ((hχ n).trans (decide_eq_true rfl)))
    exact (of_decide_eq_true h'').symm
  have : Finite ℕ := Finite.of_injective g hg
  exact not_finite ℕ

/-- The printed case: over `Type`, which is complete, cocomplete and cartesian closed, `(−)_+`
adjoins exactly one point to a finite type, as it does to a finite set above. -/
theorem card_disjointBasepoint_obj_types (X : Type) [Finite X] :
    Nat.card ((disjointBasepoint Type).obj X).right = Nat.card X + 1 := by
  refine (Nat.card_congr (Types.binaryCoproductIso X (𝟙_ Type)).toEquiv).trans ?_
  rw [types_tensorUnit_def, Nat.card_sum, Nat.card_unique (α := PUnit)]

end DisjointBasepointWidening
