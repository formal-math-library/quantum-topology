import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.InfinityCat.LeftTensored
import Canon.InfinityCat.Models.ThickSection
import Canon.InfinityCat.OperadFibration.Sanity
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.LaxAddMax
import Canon.Lemmas.InfinityCat.LeftTensoredAction
import Canon.Lemmas.InfinityCat.OrderedAction
import Canon.Lemmas.InfinityCat.OrderedActionModules
import Canon.Lemmas.SSet.CompactIso
import Canon.FurtherTheory.RelativeTensor
import Canon.InfinityCat.PresentablyMonoidal.Sanity
import Canon.Lemmas.FurtherTheory.LinearFunctors.SelfEndofunctors
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric
import Canon.Lemmas.InfinityCat.TransportNaturality
import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.PresentablyMonoidal
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Presentable
import Canon.Lemmas.InfinityCat.MonoidalTensorExists
import Canon.Lemmas.InfinityCat.TensorAdjunction
import Canon.Lemmas.FurtherNotions.SelfModule.ActionFunctors
import Canon.Lemmas.FurtherTheory.ModuleAlong.LeftActionColimits
import Canon.Lemmas.InfinityCat.IncreasingTriples
import Canon.Lemmas.InfinityCat.LastVertexMaps
import Canon.Lemmas.InfinityCat.SimplexSets

/-!
# Tests for left-tensored infinity-categories

An ordered monoid acting monotonically on a partial order is left tensored over the monoidal
category of the monoid, with the action as only action functor; tensoring with an algebra `a` is
`x ↦ a • x`.  The extended natural numbers with multiplication, acting on themselves, are
presentably left tensored relative to the second universe; with addition they are not, adding `1`
moving the least element.  A monoidal category is not left tensored over the trivial one by its
own projection.

Tensoring with an algebra exists, is determined up to natural equivalence and is the transport
along `0 ↦ 0`; for the action of a monoidal infinity-category through a monoidal functor `f` it is
the tensor product with `f a`.  A symmetric monoidal infinity-category is presentably left tensored
over itself exactly when it is presentably symmetric monoidal, as rational vector spaces are.
-/

namespace InfinityCat.LeftTensoredSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open OrderedAction MonoidBar

variable (G X : Type u) [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]

/-! ### Left-tensored infinity-categories and their actions -/

/-- Example: an ordered monoid acting on a partial order is left tensored. -/
theorem isLeftTensored_action : IsLeftTensored (orderedBarProj G) (proj G X) :=
  OrderedAction.isLeftTensored G X

/-- The last vertex edge from `[1]` is given by `0 ↦ 1`, and not by `0 ↦ 0`. -/
theorem lastVertexEdge_one :
    (NDelta.lastVertexEdge.{u} 1).edge =
        (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2))).edge ∧
      SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) ≠ SimplexCategory.δ (1 : Fin 2) := by
  refine ⟨congrArg ComposableArrows.mk₁ lastHom_one, fun h => ?_⟩
  exact absurd (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => f.toOrderHom 0) h) (by decide)

/-- Value: the action functors send the scalar `g` and the element `x` to `g • x`. -/
theorem app_of_isActionFunctor {T : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⊗
      (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) ⟶
        tensoredUnderlying (orderedBarProj G) (proj G X)}
    (h : IsActionFunctor (orderedBarProj G) (proj G X) T) (g : G) (x : X) :
    T.app _ (scalar G g, elementPt G X x) = elementPt G X (g • x) := by
  rw [(isActionFunctor_iff G X T).1 h]
  exact smulMap_app G X g x

/-- An action functor exists and is the only one. -/
theorem existsUnique_isActionFunctor :
    ∃! T, IsActionFunctor (orderedBarProj G) (proj G X) T :=
  ⟨smulMap G X, isActionFunctor_smulMap G X, fun T hT => (isActionFunctor_iff G X T).1 hT⟩

/-- The projection on the second variable is an action functor only if the action is trivial. -/
theorem not_isActionFunctor_snd (g : G) (x : X) (h : g • x ≠ x) :
    ¬ IsActionFunctor (orderedBarProj G) (proj G X) (snd _ _) := fun hT =>
  h (elementPt_injective G X (app_of_isActionFunctor G X hT g x)).symm

/-- Value: tensoring with the algebra `a` sends `x` to `a • x`. -/
theorem app_of_isTensoringBy {a : G} {h₁ : 1 ≤ a} {h₂ : a * a ≤ a}
    {F : (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) ⟶
      tensoredUnderlying (orderedBarProj G) (proj G X)}
    (h : IsTensoringBy (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂) F) (x : X) :
    F.app _ (elementPt G X x) = elementPt G X (a • x) := by
  obtain ⟨T, hT, hF⟩ := h
  rw [← eq_of_areNaturallyEquivalent (F := actFunctor G X) (b := level.{u} 0) hF]
  refine Eq.trans ?_ (app_of_isActionFunctor G X hT a x)
  exact congrArg (fun v => T.app (op ⦋0⦌) (v, elementPt G X x))
    ((const_app_vertex ((algebraForget (orderedBarProj G)).app (op ⦋0⦌) (algebraVertex a h₁ h₂))
      (elementPt G X x)).trans (algebraForget_algebraVertex a h₁ h₂))

/-- Tensoring with an algebra exists. -/
theorem exists_isTensoringBy (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) :
    ∃ F, IsTensoringBy (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂) F :=
  ⟨_, smulMap G X, isActionFunctor_smulMap G X, areNaturallyEquivalent_refl _⟩

/-- The identity is tensoring with an algebra only if that algebra acts trivially. -/
theorem not_isTensoringBy_id (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X) (h : a • x ≠ x) :
    ¬ IsTensoringBy (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂) (𝟙 _) := fun hF =>
  h (elementPt_injective G X (app_of_isTensoringBy G X hF x)).symm

variable {G} in
/-- Non-example: the monoidal category of an ordered monoid with two elements is not left
tensored over the trivial monoidal category by its projection: the fibre over `[0]` is a point,
that over `[1]` is not. -/
theorem not_isLeftTensored_orderedBarProj {g g' : G} (hgg' : g ≠ g') :
    ¬ IsLeftTensored (𝟙 (NDelta.{u} 1)) (orderedBarProj G) := by
  intro h
  obtain ⟨F, -, -, -, Gi, hGi, -⟩ := h.segal 1
  have h0 : ∀ v w : (tensoredUnderlying (𝟙 (NDelta.{u} 1)) (orderedBarProj G) : SSet.{u}) _⦋0⦌,
      v = w := fun v w => by
    obtain ⟨a, rfl⟩ : ∃ a, fibrePt (orderedBarFunctor G) (level.{u} 0) a = v :=
      ⟨_, fibrePt_fibreVal v⟩
    obtain ⟨b, rfl⟩ : ∃ b, fibrePt (orderedBarFunctor G) (level.{u} 0) b = w :=
      ⟨_, fibrePt_fibreVal w⟩
    exact congrArg (fibrePt _ _) (funext fun i : Fin 0 => i.elim0)
  have h' := eq_of_areNaturallyEquivalent (F := orderedBarFunctor G) (b := level.{u} 1) hGi
  refine hgg' (scalar_injective G ?_)
  have hv : ∀ v : (fibre (orderedBarProj G ≫ 𝟙 _) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) :
      SSet.{u}) _⦋0⦌, v = Gi.app _ ((fibreMap (q := 𝟙 (NDelta.{u} 1)) (orderedBarProj G) rfl
        (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).app _ v, F.app _ v) := fun v =>
    congrFun (congrArg (fun φ : (fibre (orderedBarProj G ≫ 𝟙 _)
      (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶ _ => ⇑(φ.app (op ⦋0⦌))) h') v
  refine (hv (scalar G g)).trans (Eq.trans ?_ (hv (scalar G g')).symm)
  refine congrArg (Gi.app (op ⦋0⦌)) (Prod.ext (Subtype.ext ?_) (h0 _ _))
  exact ((congrArg ((orderedBarProj G).app (op ⦋0⦌)) (fibrePt_val _)).trans
    (ComposableArrows.ext₀ rfl)).trans
      ((congrArg ((orderedBarProj G).app (op ⦋0⦌)) (fibrePt_val _)).trans
        (ComposableArrows.ext₀ rfl)).symm

/-- The underlying infinity-category of an action on a partial order with least upper bounds of
all sets is presentable relative to the next universe. -/
theorem isPresentable_action (hX : ∀ S : Set X, ∃ b, IsLUB S b) :
    ∃ _ : Quasicategory (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}),
      IsPresentable.{u + 1} (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) := by
  have hq : Quasicategory (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) :=
    @quasicategory_fibre _ _ _ (OrderedAction.isLeftTensored G X).isCoCartesianFibration.1 _
  obtain ⟨hc, hl, κ, S, hκ, hS, hcomp, hgen⟩ :=
    (PresentableCategorySanity.isPresentable_succ_nerve_iff X).2 hX
  obtain ⟨S', hS', hcomp', hgen'⟩ := exists_generators_of_iso (elementIso G X)
    ⟨S, hS, hcomp, hgen⟩
  exact ⟨hq, exists_isColimitCocone_of_iso (elementIso G X) hc,
    exists_small_isWeakEquivalence_homSpace_of_iso (elementIso G X) hl,
    κ, S', hκ, hS', hcomp', hgen'⟩

/-- A monotone map that preserves all least upper bounds gives a map of nerves that preserves
small colimits. -/
theorem preservesSmallColimits_nerveMap_iff {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} (hf : Monotone f) (h : ∀ S b, IsLUB S b → IsLUB (f '' S) (f b)) :
    SSet.PreservesSmallColimits.{u + 1} (nerveMap hf.functor) := by
  intro K _ p c hc
  rw [mapsToColimit_nerve_iff_isLUB]
  have h' := h _ _ ((isColimitCocone_nerve_iff_isLUB p c).1 hc)
  rw [← Set.range_comp] at h'
  exact h'

/-- An action is presentably left tensored when it preserves all least upper bounds in each
variable and the partial order has them all. -/
theorem isPresentablyLeftTensored_action (hX : ∀ S : Set X, ∃ b, IsLUB S b)
    (h₁ : ∀ (x : X) (S : Set G) (b : G), IsLUB S b → IsLUB ((· • x) '' S) (b • x))
    (h₂ : ∀ (g : G) (S : Set X) (b : X), IsLUB S b → IsLUB ((g • ·) '' S) (g • b)) :
    IsPresentablyLeftTensored.{u + 1} (orderedBarProj G) (proj G X) := by
  refine ⟨OrderedAction.isLeftTensored G X, isPresentable_action G X hX, fun T hT => ?_⟩
  rw [(isActionFunctor_iff G X T).1 hT]
  refine ⟨fun v => ?_, fun v => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_elementPt G X v
    rw [lift_const_elementPt_smulMap]
    exact (preservesSmallColimits_conj_iff (scalarIso G) (elementIso G X) _).2
      (preservesSmallColimits_nerveMap_iff (monotone_smul_left G X x) (h₁ x))
  · obtain ⟨g, rfl⟩ := exists_scalar G v
    rw [lift_const_scalar_smulMap]
    exact (preservesSmallColimits_conj_iff (elementIso G X) (elementIso G X) _).2
      (preservesSmallColimits_nerveMap_iff (monotone_smul_right G X g) (h₂ g))

/-- An action with a least element that some scalar moves is not presentably left tensored. -/
theorem not_isPresentablyLeftTensored_of_smul_bot_ne.{w} (g : G) (x : X) (hx : IsLUB ∅ x)
    (h : g • x ≠ x) : ¬ IsPresentablyLeftTensored.{w} (orderedBarProj G) (proj G X) := fun hP => by
  have h' := (hP.2.2 _ (isActionFunctor_smulMap G X)).2 (scalar G g)
  rw [lift_const_scalar_smulMap, preservesSmallColimits_conj_iff] at h'
  let E : SSet.{u} := ((⊥ : (nerve X).Subcomplex) : SSet.{u})
  have hE : IsEmpty (E _⦋0⦌) := ⟨fun k => k.2.elim⟩
  let p : E ⟶ nerve X := (⊥ : (nerve X).Subcomplex).ι
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p x fun k => isEmptyElim k
  have hempty : Set.range (fun k : E _⦋0⦌ => nerveEquiv (p.app _ k)) = ∅ :=
    Set.range_eq_empty _
  have hcol : SSet.IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, hempty, hc]
    exact hx
  have h'' := h' E (fun n => by
    have : IsEmpty (E.obj n) := ⟨fun k => k.2.elim⟩
    infer_instance) p c hcol
  rw [mapsToColimit_nerve_iff_isLUB, Set.range_eq_empty _] at h''
  have e : nerveEquiv ((nerveMap (monotone_smul_right G X g).functor).app (op ⦋0⦌)
      (coconeApex c)) = g • x := congrArg (g • ·) hc
  exact h ((e ▸ h'').unique hx)

/-! ### The extended natural numbers -/

instance : MulLeftMono ℕ∞ := ⟨fun _ _ _ h => mul_le_mul' le_rfl h⟩

instance : IsOrderedSMul ℕ∞ ℕ∞ :=
  ⟨fun _ _ h _ => mul_le_mul' le_rfl h, fun _ _ h _ => mul_le_mul' h le_rfl⟩

/-- Multiplication by an extended natural number preserves all least upper bounds. -/
theorem isLUB_mul_left (a : ℕ∞) {S : Set ℕ∞} {b : ℕ∞} (h : IsLUB S b) :
    IsLUB ((a * ·) '' S) (a * b) := by
  obtain rfl : sSup S = b := h.sSup_eq
  rw [ENat.mul_sSup, ← sSup_image]
  exact isLUB_sSup _

/-- Example: the extended natural numbers with multiplication, acting on themselves, are
presentably left tensored relative to the second universe. -/
theorem isPresentablyLeftTensored_enat :
    IsPresentablyLeftTensored.{1} (orderedBarProj ℕ∞) (proj ℕ∞ ℕ∞) :=
  isPresentablyLeftTensored_action ℕ∞ ℕ∞ (fun S => ⟨sSup S, isLUB_sSup S⟩)
    (fun x S b h => by
      simp only [smul_eq_mul, mul_comm _ x]
      exact isLUB_mul_left x h)
    fun g _ _ h => isLUB_mul_left g h

/-- Example: the extended natural numbers with addition, acting on themselves, are left tensored.
Adding `⊤` is not invertible, so a family is not determined by its scalars and the image of its
marked entry. -/
theorem isLeftTensored_enat_add :
    IsLeftTensored (orderedBarProj (Multiplicative ℕ∞))
      (proj (Multiplicative ℕ∞) (Multiplicative ℕ∞)) :=
  isLeftTensored_action _ _

/-- Non-example: the extended natural numbers with addition, acting on themselves, are left
tensored with a presentable underlying infinity-category, and they are not presentably left
tensored: adding `1` does not preserve the empty colimit. -/
theorem not_isPresentablyLeftTensored_enat_add :
    IsLeftTensored (orderedBarProj (Multiplicative ℕ∞))
        (proj (Multiplicative ℕ∞) (Multiplicative ℕ∞)) ∧
      (∃ _ : Quasicategory (tensoredUnderlying (orderedBarProj (Multiplicative ℕ∞))
          (proj (Multiplicative ℕ∞) (Multiplicative ℕ∞)) : SSet.{0}),
        IsPresentable.{1} (tensoredUnderlying (orderedBarProj (Multiplicative ℕ∞))
          (proj (Multiplicative ℕ∞) (Multiplicative ℕ∞)) : SSet.{0})) ∧
      ¬ IsPresentablyLeftTensored.{1} (orderedBarProj (Multiplicative ℕ∞))
        (proj (Multiplicative ℕ∞) (Multiplicative ℕ∞)) :=
  ⟨OrderedAction.isLeftTensored _ _,
    isPresentable_action _ _ (fun S => ⟨(sSup (α := ℕ∞) S : ℕ∞), isLUB_sSup (α := ℕ∞) S⟩),
    not_isPresentablyLeftTensored_of_smul_bot_ne _ _ (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 0) (isLUB_empty_iff.2 fun a => (zero_le : (0 : ℕ∞) ≤ a.toAdd))
      (by decide)⟩

/-- Adding extended natural numbers is the only action functor of their addition on themselves. -/
theorem existsUnique_isActionFunctor_enat_add :
    ∃! T, IsActionFunctor (orderedBarProj (Multiplicative ℕ∞))
      (proj (Multiplicative ℕ∞) (Multiplicative ℕ∞)) T :=
  existsUnique_isActionFunctor (Multiplicative ℕ∞) (Multiplicative ℕ∞)

/-- Tensoring with the algebra `⊤` of addition is not the identity. -/
theorem not_isTensoringBy_id_enat_add :
    ¬ IsTensoringBy (orderedBarProj (Multiplicative ℕ∞))
      (proj (Multiplicative ℕ∞) (Multiplicative ℕ∞))
      (algebraVertex (Multiplicative.ofAdd (⊤ : ℕ∞)) (le_top (α := ℕ∞)) (le_top (α := ℕ∞))) (𝟙 _) :=
  not_isTensoringBy_id _ _ _ _ _ (Multiplicative.ofAdd (0 : ℕ∞)) (by decide)

/-- Non-example: the natural numbers with multiplication, acting on themselves, are left
tensored and not presentably: the natural numbers have no least upper bound. -/
theorem not_isPresentablyLeftTensored_nat :
    ¬ IsPresentablyLeftTensored.{1} (orderedBarProj ℕ) (proj ℕ ℕ) := fun hP => by
  obtain ⟨hq, hc, -⟩ := hP.2.1
  obtain ⟨c, hcol⟩ := exists_isColimitCocone_of_iso (elementIso ℕ ℕ).symm hc (nerve ℕ)
    (fun _ => inferInstance) (𝟙 _)
  have hb := ((isColimitCocone_nerve_iff_isLUB (𝟙 (nerve ℕ)) c).1 hcol).1
    ⟨nerveEquiv.symm (nerveEquiv (coconeApex c) + 1), rfl⟩
  exact Nat.not_succ_le_self (nerveEquiv (coconeApex c)) hb

/-- Non-example: the projection of a monoidal category with two objects is not presentably left
tensored over the trivial one, though its fibre over `[0]` is a point. -/
theorem not_isPresentablyLeftTensored_orderedBarProj.{w} :
    ¬ IsPresentablyLeftTensored.{w} (𝟙 (NDelta.{0} 1)) (orderedBarProj ℕ∞) := fun h =>
  not_isLeftTensored_orderedBarProj (zero_ne_one : (0 : ℕ∞) ≠ 1) h.1

/-- An action is not presentably left tensored if the least scalar does not send an element to
the least element, whatever the translations by single scalars preserve. -/
theorem not_isPresentablyLeftTensored_of_bot_smul_ne.{w} (g₀ : G) (hg : IsLUB ∅ g₀) (x x₀ : X)
    (hx : IsLUB ∅ x₀) (h : g₀ • x ≠ x₀) :
    ¬ IsPresentablyLeftTensored.{w} (orderedBarProj G) (proj G X) := fun hP => by
  have h' := (hP.2.2 _ (isActionFunctor_smulMap G X)).1 (elementPt G X x)
  rw [lift_const_elementPt_smulMap, preservesSmallColimits_conj_iff] at h'
  let E : SSet.{u} := ((⊥ : (nerve G).Subcomplex) : SSet.{u})
  have hE : IsEmpty (E _⦋0⦌) := ⟨fun k => k.2.elim⟩
  let p : E ⟶ nerve G := (⊥ : (nerve G).Subcomplex).ι
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p g₀ fun k => isEmptyElim k
  have hcol : SSet.IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, Set.range_eq_empty _, hc]
    exact hg
  have h'' := h' E (fun n => by
    have : IsEmpty (E.obj n) := ⟨fun k => k.2.elim⟩
    infer_instance) p c hcol
  rw [mapsToColimit_nerve_iff_isLUB, Set.range_eq_empty _] at h''
  have e : nerveEquiv ((nerveMap (monotone_smul_left G X x).functor).app (op ⦋0⦌)
      (coconeApex c)) = g₀ • x := congrArg (· • x) hc
  exact h ((e ▸ h'').unique hx)

/-- The one scalar acting on the extended natural numbers by the identity. -/
local instance pointAction : MulAction PUnit.{1} ℕ∞ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Multiplication of the one scalar is monotone. -/
local instance point_mulLeftMono : MulLeftMono PUnit.{1} := ⟨fun _ _ _ _ => le_refl _⟩

/-- Multiplication of the one scalar is monotone on the right. -/
local instance point_mulRightMono : MulRightMono PUnit.{1} := ⟨fun _ _ _ _ => le_refl _⟩

/-- The action of one scalar is monotone. -/
local instance pointAction_isOrderedSMul : IsOrderedSMul PUnit.{1} ℕ∞ :=
  ⟨fun _ _ h _ => h, fun _ _ _ _ => le_rfl⟩

/-- Non-example: one scalar acting by the identity on the extended natural numbers.  The underlying
infinity-category is presentable and the action by each object preserves small colimits, as the
presentability of modules over an algebra requires; still the action is not presentably left
tensored, as the least scalar moves nothing to the least element. -/
theorem not_isPresentablyLeftTensored_point :
    IsLeftTensored (orderedBarProj PUnit.{1}) (proj PUnit.{1} ℕ∞) ∧
      (∃ _ : Quasicategory (tensoredUnderlying (orderedBarProj PUnit.{1})
          (proj PUnit.{1} ℕ∞) : SSet.{0}),
        IsPresentable.{1} (tensoredUnderlying (orderedBarProj PUnit.{1})
          (proj PUnit.{1} ℕ∞) : SSet.{0})) ∧
      (∀ T, IsActionFunctor (orderedBarProj PUnit.{1}) (proj PUnit.{1} ℕ∞) T → ∀ g,
        SSet.PreservesSmallColimits.{1} (lift (SSet.const g) (𝟙 _) ≫ T)) ∧
      ¬ IsPresentablyLeftTensored.{1} (orderedBarProj PUnit.{1}) (proj PUnit.{1} ℕ∞) := by
  refine ⟨OrderedAction.isLeftTensored _ _,
    isPresentable_action _ _ fun S => ⟨sSup S, isLUB_sSup S⟩, fun T hT v => ?_,
    not_isPresentablyLeftTensored_of_bot_smul_ne _ _ PUnit.unit
      (isLUB_empty_iff.2 fun _ => le_of_eq (Subsingleton.elim _ _)) (1 : ℕ∞) 0
      (isLUB_empty_iff.2 fun _ => zero_le) one_ne_zero⟩
  obtain ⟨g, rfl⟩ := exists_scalar PUnit.{1} v
  rw [(isActionFunctor_iff _ _ T).1 hT, lift_const_scalar_smulMap]
  exact (preservesSmallColimits_conj_iff (elementIso _ _) (elementIso _ _) _).2
    (preservesSmallColimits_nerveMap_iff (monotone_smul_right _ _ g)
      fun S b (h : IsLUB S b) => show IsLUB (id '' S) b from (Set.image_id S).symm ▸ h)

/-! ### Each condition on a left-tensored infinity-category matters -/

/-- The inclusion of the empty simplicial set into the base. -/
noncomputable abbrev emptyProj : ((⊥ : (NDelta.{u} 1).Subcomplex) : SSet.{u}) ⟶ NDelta.{u} 1 :=
  (⊥ : (NDelta.{u} 1).Subcomplex).ι

/-- The base must be monoidal: the identity of the empty simplicial set has all the other
properties of a left action, and the empty simplicial set is no monoidal category. -/
theorem not_isLeftTensored_empty : ¬ IsLeftTensored emptyProj.{u} (𝟙 _) := fun h => by
  obtain ⟨F, -, -, -, G, -⟩ := h.isDeltaMonoidal.segal fun _ => ⦋0⦌
  let v : Δ[0] ⟶ (fibre emptyProj.{u} (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) :=
    Limits.Pi.lift (fun c : DeltaN.Cell fun _ : Fin 1 => ⦋0⦌ => (c 0).elim0) ≫ G
  exact (yonedaEquiv v).1.2

/-- The projection must be an isofibration: the section of a monoidal category equivalent to a
point at one of its two objects has the other properties of a left action on a point, and the
isomorphism of that object with the other one does not lift. -/
theorem not_isLeftTensored_thickSection :
    let r : NDelta.{0} 1 ⟶ NDelta.{0} 1 ⊗ nerve (Codiscrete Bool) :=
      lift (𝟙 _) (SSet.const (nerveEquiv.symm (Codiscrete.mk false)))
    let p := fst (NDelta.{0} 1) (nerve (Codiscrete Bool))
    IsDeltaMonoidal 1 p ∧ IsCoCartesianFibration (r ≫ p) ∧
      (∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e)) ∧
      (∀ n : ℕ, ∃ F, IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) F ∧
        IsEquivalence (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F)) ∧
      ¬ IsLeftTensored p r :=
  ⟨ThickPoint.section_properties.1, ThickPoint.section_properties.2.1,
    ThickPoint.section_properties.2.2.1, ThickPoint.section_properties.2.2.2,
    fun h => not_isIsofibration_lift_id_const (B := Bool) (NDelta.pt fun _ => ⦋0⦌)
    (b := false) (b' := true) Bool.false_ne_true
    ⟨h.isIsofibration.2.2.1.mem, fun x e he ⟨I⟩ => by
      obtain ⟨_, e', ⟨I'⟩, h'⟩ := h.isIsofibration.2.2.2 x _ (Edge.mk e he rfl) ⟨I.ofEq rfl⟩
      exact ⟨e'.edge, e'.src_eq, h', ⟨I'.ofEq rfl⟩⟩⟩⟩

/-- Preservation of coCartesian edges matters: the identity of the natural numbers, a lax
monoidal functor from addition to maximum, has every other property of a left action on a point,
and it is none. -/
theorem not_isLeftTensored_lax :
    IsDeltaMonoidal 1 (orderedBarProj LaxAddMax.MaxNat) ∧ IsIsofibration LaxAddMax.proj ∧
      IsCoCartesianFibration (LaxAddMax.proj ≫ orderedBarProj LaxAddMax.MaxNat) ∧
      (∀ n : ℕ, ∃ F, IsAssociatedFunctor (LaxAddMax.proj ≫ orderedBarProj LaxAddMax.MaxNat)
        (NDelta.lastVertexEdge n) F ∧ IsEquivalence
          (lift (fibreMap LaxAddMax.proj rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F)) ∧
      ¬ IsLeftTensored (orderedBarProj LaxAddMax.MaxNat) LaxAddMax.proj :=
  ⟨MonoidBar.isDeltaMonoidal_orderedBarProj _, LaxAddMax.isIsofibration_proj,
    LaxAddMax.isCoCartesianFibration_proj, LaxAddMax.segal, fun h => by
      obtain ⟨e, he, he'⟩ := LaxAddMax.not_isCoCartesianEdge_map
      exact he' (h.isCoCartesianEdge_map e he)⟩

/-- The Segal condition matters over every `[d]`: with one object over `[n]` for `n < d` and two over
`[d]`, the sets of injective maps `[d] → [n]` have every other property of a left action of the
trivial monoidal category on a point, the Segal condition below `[d]` too, and they are none. -/
theorem not_isLeftTensored_simplexSets {d : ℕ} (hd : 0 < d) :
    IsDeltaMonoidal 1 (𝟙 (NDelta.{u} 1)) ∧ IsIsofibration (SimplexSets.proj.{u} d) ∧
      IsCoCartesianFibration (SimplexSets.proj.{u} d ≫ 𝟙 _) ∧
      (∀ e, IsCoCartesianEdge (SimplexSets.proj.{u} d ≫ 𝟙 _) e →
        IsCoCartesianEdge (𝟙 _) ((SimplexSets.proj.{u} d).app _ e)) ∧
      (∀ n < d, ∃ F,
        IsAssociatedFunctor (SimplexSets.proj.{u} d ≫ 𝟙 _) (NDelta.lastVertexEdge n) F ∧
          IsEquivalence (lift (fibreMap (SimplexSets.proj.{u} d) rfl
            (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F)) ∧
      ¬ IsLeftTensored (𝟙 _) (SimplexSets.proj.{u} d) :=
  let ⟨h₁, h₂, h₃, h₄, h₅⟩ := SimplexSets.properties.{u} hd
  ⟨h₁, h₂, h₃, h₄, h₅, fun h => by
    obtain ⟨F, -, hF⟩ := h.segal d
    exact SimplexSets.not_isEquivalence hd F hF⟩

/-- The *Segal condition over `[n]`* of an action on `M`: an object over `[n]` is an object of the
algebra over `[n]` and an object of the underlying infinity-category. -/
def SegalAt {A M : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (n : ℕ) : Prop :=
  ∃ F, IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) F ∧
    IsEquivalence (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F)

/-- In short: the Segal condition over every `[n]` with `n < d` does not suffice. -/
theorem not_isLeftTensored_of_segalAt {d : ℕ} (hd : 0 < d) :
    IsDeltaMonoidal 1 (𝟙 (NDelta.{u} 1)) ∧ IsIsofibration (SimplexSets.proj.{u} d) ∧
      IsCoCartesianFibration (SimplexSets.proj.{u} d ≫ 𝟙 _) ∧
      (∀ e, IsCoCartesianEdge (SimplexSets.proj.{u} d ≫ 𝟙 _) e →
        IsCoCartesianEdge (𝟙 _) ((SimplexSets.proj.{u} d).app _ e)) ∧
      (∀ n < d, SegalAt (𝟙 _) (SimplexSets.proj.{u} d) n) ∧
      ¬ IsLeftTensored (𝟙 _) (SimplexSets.proj.{u} d) :=
  not_isLeftTensored_simplexSets hd

/-! ### Tensoring with an algebra -/

section Tensoring

open FurtherTheory

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The action functors of a left-tensored infinity-category are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isActionFunctor (h : IsLeftTensored p r) {T T'}
    (hT : IsActionFunctor p r T) (hT' : IsActionFunctor p r T') : AreNaturallyEquivalent T T' :=
  h.areNaturallyEquivalent_of_isActionFunctor hT hT'

/-- An action functor exists and is determined up to natural equivalence. -/
theorem exists_isActionFunctor_iff (h : IsLeftTensored p r) :
    ∃ T, ∀ T', IsActionFunctor p r T' ↔ AreNaturallyEquivalent T T' :=
  h.exists_isActionFunctor_iff

/-- Tensoring with an algebra exists and is determined up to natural equivalence. -/
theorem exists_isTensoringBy_iff (h : IsLeftTensored p r) (a : (algebraObjects p) _⦋0⦌) :
    ∃ G, ∀ G', IsTensoringBy p r a G' ↔ AreNaturallyEquivalent G G' := by
  obtain ⟨T, hT⟩ := ModuleAlong.exists_isActionFunctor h
  have := h.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre _ _
  exact ⟨_, fun G' => ⟨fun ⟨_, hT', e⟩ => ((areNaturallyEquivalent_of_isActionFunctor h hT
    hT').comp_left _).trans e, fun e => ⟨T, hT, e⟩⟩⟩

/-- Tensoring with an algebra whose underlying object is the unit is the identity. -/
theorem isTensoringBy_id_of_isMonoidalUnit (h : IsLeftTensored p r) {a : (algebraObjects p) _⦋0⦌}
    (ha : IsMonoidalUnit p ((algebraForget p).app _ a)) : IsTensoringBy p r a (𝟙 _) := by
  obtain ⟨T, hT⟩ := ModuleAlong.exists_isActionFunctor h
  obtain ⟨F, D, hF, hD, e⟩ := id hT
  obtain ⟨hp, U, y, ε, hU, hε⟩ := ha
  have hc := h.isCoCartesianFibration
  have := hc.1
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨S, hS⟩ := hc.exists_isAssociatedFunctor
    (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1)))
  obtain ⟨H, hH⟩ : ∃ H : (tensoredUnderlying p r : SSet.{u}) ⟶ tensoredUnderlying p r,
      IsAssociatedFunctor (r ≫ p) (nerve.edgeMk (𝟙 (op (DeltaN.of fun _ : Fin 1 => ⦋0⦌)))) H :=
    hc.exists_isAssociatedFunctor _
  have hSG (i : Fin 2) {G : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
      tensoredUnderlying p r}
      (hG : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ i)) G) :
      AreNaturallyEquivalent (S ≫ G) (𝟙 (tensoredUnderlying p r : SSet.{u})) := by
    have h₁ : AreNaturallyEquivalent (S ≫ G) H :=
      hS.areNaturallyEquivalent_comp hc (congrArg Quiver.Hom.op (funext fun _ => by
        fin_cases i
        exacts [SimplexCategory.δ_comp_σ_self (i := 0), SimplexCategory.δ_comp_σ_succ (i := 0)]))
          hG hH
    exact h₁.trans (hH.areNaturallyEquivalent_edgeMk_id hc)
  have hSr := hS.areNaturallyEquivalent_comp_fibreMap hp.isCoCartesianFibration r rfl
    h.isCoCartesianEdge_map hU
  have hy := (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_to_pt_zero hp
    (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋0⦌)) (SSet.const y)).comp_right U
  have k : AreNaturallyEquivalent (S ≫ fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌))
      (SSet.const ((algebraForget p).app _ a)) := by
    refine hSr.trans (hy.trans ?_)
    rw [const_comp]
    exact FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge hε
  refine ⟨T, hT, ?_⟩
  have e₁ := e.comp_left S
  have e₂ := (k.prod_lift (hSG 0 hF)).comp_right T
  rw [← comp_lift] at e₂
  exact e₂.symm.trans ((cast (congrArg (AreNaturallyEquivalent _) (Category.assoc _ _ _).symm)
    e₁).symm.trans (hSG 1 hD))

/-- Tensoring with an algebra `a` is the transport along `0 ↦ 0`: it takes a family `N` of objects
over the underlying object of `a`, known by their last entries, to their transports. -/
theorem areNaturallyEquivalent_transport (hc : IsCoCartesianFibration (r ≫ p))
    {a : (algebraObjects p) _⦋0⦌} {G} (h : IsTensoringBy p r a G)
    {F D : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))) F)
    (hD : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))) D)
    {K : SSet.{u}} (N : K ⟶ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}))
    (hN : N ≫ fibreMap r rfl _ = SSet.const ((algebraForget p).app _ a)) :
    AreNaturallyEquivalent (N ≫ D) ((N ≫ F) ≫ G) := by
  obtain ⟨T, ⟨F', D', hF', hD', e⟩, hG⟩ := h
  have := hc.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre _ _
  have k := ((hD.areNaturallyEquivalent hc rfl hD').trans e).comp_left N
  have k' := (((hF'.areNaturallyEquivalent hc rfl hF).lift
    (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌))).comp_left N).comp_right T
  have k'' := hG.comp_left (N ≫ F)
  rw [← Category.assoc (N ≫ F), comp_lift, Category.comp_id, comp_const] at k''
  simp only [comp_lift, hN] at k'
  have q : N ≫ lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F' ≫ T =
      lift (SSet.const ((algebraForget p).app _ a)) (N ≫ F') ≫ T :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T)
      ((comp_lift _ _ _).trans (congrArg (fun φ => lift φ (N ≫ F')) hN)))
  exact (k.trans (cast (congrArg (AreNaturallyEquivalent · _) q.symm) k')).trans k''

end Tensoring

/-! ### Actions through monoidal functors -/

universe w

section MonoidalFunctor

open FurtherTheory

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- Value: where `A` acts on `B` through a monoidal functor `f`, tensoring with an algebra `a` is
the tensor product with `f a`, under an equivalence that does not depend on `a`. -/
theorem exists_isTensoringBy_eq_tensor (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) :
    ∃ S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶
        deltaUnderlying 1 q, IsEquivalence S ∧
      ∀ a G T, IsTensoringBy p (leftModuleOfFunctor.toAlgebra q f) a G → IsMonoidalProduct q T →
        AreNaturallyEquivalent (G ≫ S) (S ≫ lift (SSet.const ((fibreMap f hf.1
          (NDelta.corolla 1)).app _ ((algebraForget p).app _ a))) (𝟙 _) ≫ T) := by
  refine ⟨ModuleAlong.fibreSource hf.1 0, ModuleAlong.isEquivalence_fibreSource_zero hp hq hf.1,
    fun a G T ⟨T', hT', e⟩ hT => ?_⟩
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u}) := quasicategory_fibre _ _
  have k := (ModuleAlong.areNaturallyEquivalent_action hp hf hT' hT).comp_left
    (lift (SSet.const ((algebraForget p).app _ a)) (𝟙 _))
  have k' := e.comp_right (ModuleAlong.fibreSource hf.1 0)
  have hS : ∀ {X Y N P Q : SSet.{u}} (F : X ⟶ Y) (S : N ⟶ P) (x : X _⦋0⦌) (T : Y ⊗ P ⟶ Q),
      lift (SSet.const x) (𝟙 N) ≫ (F ⊗ₘ S) ≫ T =
        S ≫ lift (SSet.const (F.app _ x)) (𝟙 P) ≫ T := fun F S x T => by
    rw [lift_map_assoc, comp_lift_assoc, Category.id_comp, Category.comp_id, comp_const,
      SSet.const_comp]
  exact (cast (congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)) k').symm.trans
    (cast (congrArg (AreNaturallyEquivalent _) (hS _ _ _ _)) k)

/-- Example: a monoidal functor `f` that preserves small colimits makes its target presentably left
tensored over its source, if the target is presentable and its tensor product preserves small
colimits in each variable. -/
theorem isPresentablyLeftTensored_of_isMonoidalFunctor (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f)
    (hfc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NDelta.corolla 1)))
    (hB : ∃ _ : Quasicategory (deltaUnderlying 1 q : SSet.{u}),
      IsPresentable.{w} (deltaUnderlying 1 q : SSet.{u}))
    (hc : ∀ T, IsMonoidalProduct q T → PreservesColimitsInEachVariable.{w} T) :
    IsPresentablyLeftTensored.{w} p (leftModuleOfFunctor.toAlgebra q f) := by
  have hS := ModuleAlong.isEquivalence_fibreSource_zero hp hq hf.1
  obtain ⟨_, _, -⟩ := id hS
  obtain ⟨_, hB⟩ := hB
  exact ⟨LeftTensored.isLeftTensored_leftModuleOfFunctor hp hq hf,
    ⟨inferInstance, hS.isPresentable_iff.2 hB⟩,
    fun _ hT => ModuleAlong.preservesColimitsInEachVariable_action hp hq hf hfc hc hT⟩

/-- A monoidal infinity-category is presentably left tensored over itself exactly when it is
presentable and its tensor product preserves small colimits in each variable. -/
theorem isPresentablyLeftTensored_self_iff (hp : IsDeltaMonoidal 1 p) :
    IsPresentablyLeftTensored.{w} p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ↔
      (∃ _ : Quasicategory (deltaUnderlying 1 p : SSet.{u}),
        IsPresentable.{w} (deltaUnderlying 1 p : SSet.{u})) ∧
        ∀ T, IsMonoidalProduct p T → PreservesColimitsInEachVariable.{w} T := by
  have hid : IsMonoidalFunctor p p (𝟙 A) := ⟨Category.id_comp p, fun _ he => he⟩
  have hS := ModuleAlong.isEquivalence_fibreSource_zero hp hp hid.1
  refine ⟨fun h => ⟨?_, fun T hT => preservesColimitsInEachVariable_of_toAlgebra hp h hT⟩,
    fun h => isPresentablyLeftTensored_of_isMonoidalFunctor hp hp hid
      (PresentableObj.preservesSmallColimits_id _) h.1 h.2⟩
  obtain ⟨_, hq, -⟩ := id hS
  obtain ⟨_, h⟩ := h.2.1
  exact ⟨hq, hS.isPresentable_iff.1 h⟩

/-- A symmetric monoidal infinity-category is presentably left tensored over itself exactly when it
is presentably symmetric monoidal. -/
theorem isPresentablyLeftTensored_symmetric_iff {C : SymmetricMonoidalInfinityCategory.{u}} {T₀}
    (hT₀ : C.IsTensorProduct T₀) :
    IsPresentablyLeftTensored.{w} (associativeMonoidal C.proj)
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) (𝟙 _)) ↔
      C.IsPresentablySymmetricMonoidal.{w} := by
  have := C.isSymmetricMonoidal
  have := isIso_associativeUnderlying C.proj
  let e := asIso (associativeUnderlying C.proj)
  have hC : Quasicategory (underlying C.proj : SSet.{u}) :=
    FoundationalLemmas.quasicategory_underlying C
  have hA : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    quasicategory_of_iso e.symm
  have he : IsEquivalence e.hom := isEquivalence_of_isIso _
  have he' : IsEquivalence e.inv := isEquivalence_of_isIso _
  rw [isPresentablyLeftTensored_self_iff (isDeltaMonoidal_associativeMonoidal C.proj)]
  refine and_congr ⟨fun ⟨_, h⟩ => ⟨hC, he.isPresentable_iff.1 h⟩,
    fun ⟨_, h⟩ => ⟨hA, he.isPresentable_iff.2 h⟩⟩ ⟨fun h T hT => ?_, fun h T hT => ?_⟩
  · refine ModuleAlong.preservesColimitsInEachVariable_of_comp he' he'.preservesSmallColimits
      he'.preservesSmallColimits (h _ hT.isMonoidalProduct) ?_
    simpa [e] using areNaturallyEquivalent_refl (T ≫ e.inv)
  · refine ModuleAlong.preservesColimitsInEachVariable_of_comp he he.preservesSmallColimits
      he.preservesSmallColimits (h _ hT₀) ?_
    simpa [e] using (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_of_isMonoidalProduct
      hT hT₀.isMonoidalProduct).comp_right e.hom

open FoundationalLemmas.TensorPresentable in
/-- Example: rational vector spaces are presentably left tensored over themselves. -/
theorem isPresentablyLeftTensored_vectorSpaces :
    IsPresentablyLeftTensored.{0} (associativeMonoidal RatVect.vectTensor.proj)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal _) (𝟙 _)) := by
  obtain ⟨T, hT, -⟩ := RatVect.exists_isTensorProduct
  exact (isPresentablyLeftTensored_symmetric_iff hT).2
    ((isTensorPresentable_iff_isPresentablySymmetricMonoidal _ _).1
      RatVect.isTensorPresentable_vectTensor).2.2.2

end MonoidalFunctor

/-- **Modules among presentable infinity-categories.**  Over a monoidal infinity-category whose
tensor product preserves small colimits in each variable, presentably left tensored means that both
have small colimits, that tensor product and action preserve them in each variable, and that the
underlying infinity-category is presentable. -/
theorem isPresentablyLeftTensored_iff_isCocontinuouslyTensored {A M : SSet.{w + 1}}
    {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A}
    (hp : HasSmallColimits.{w} (deltaUnderlying 1 p : SSet.{w + 1}))
    (ht : ∀ T, IsMonoidalProduct p T → PreservesColimitsInEachVariable.{w} T) :
    IsPresentablyLeftTensored.{w} p r ↔ FurtherTheory.IsCocontinuouslyTensored.{w} p r ∧
      ∃ _ : Quasicategory (tensoredUnderlying p r : SSet.{w + 1}),
        IsPresentable.{w} (tensoredUnderlying p r : SSet.{w + 1}) :=
  ⟨fun h => ⟨⟨h.1, hp, h.2.1.2.1, ht, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.tensored, h.2, h.1.action⟩⟩

/-- The Segal condition matters for every `[n]`: the sets of increasing triples of vertices have
every other property of a left action of the trivial monoidal category on a point, and the Segal
condition over `[0]` and `[1]`, where the empty set is the only one; over `[2]` there are two. -/
theorem not_isLeftTensored_increasingTriples :
    IsDeltaMonoidal 1 (𝟙 (NDelta.{0} 1)) ∧ IsIsofibration IncreasingTriples.proj ∧
      IsCoCartesianFibration (IncreasingTriples.proj ≫ 𝟙 _) ∧
      (∀ e, IsCoCartesianEdge (IncreasingTriples.proj ≫ 𝟙 _) e →
        IsCoCartesianEdge (𝟙 (NDelta.{0} 1)) (IncreasingTriples.proj.app _ e)) ∧
      (∀ n ≤ 1, ∃ F, IsAssociatedFunctor (IncreasingTriples.proj ≫ 𝟙 _)
          (NDelta.lastVertexEdge n) F ∧
        IsEquivalence
          (lift (fibreMap IncreasingTriples.proj rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F)) ∧
      ¬ IsLeftTensored (𝟙 _) IncreasingTriples.proj :=
  ⟨DeltaMonoidalSanity.isDeltaMonoidal_id, IncreasingTriples.isIsofibration_proj,
    OrderedElements.isCoCartesianFibration_nerveMap_π _, fun _ _ => isCoCartesianEdge_id _,
    fun _ => IncreasingTriples.segal, fun h => by
      obtain ⟨F, -, hF⟩ := h.segal 2
      exact IncreasingTriples.not_isEquivalence_two F hF⟩

end InfinityCat.LeftTensoredSanity
