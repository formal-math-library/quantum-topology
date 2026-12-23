import Canon.CategoryTheory.Monoidal.Generators
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MorphismProperty.Sanity

universe u

end CategoryTheory.MorphismProperty.Sanity

namespace IsCountableInterOfDenseOpen.Sanity

open Topology.WithUpperSet

/-- The whole space is residual, as the intersection of the empty collection.
Catalogue: qt-def-residual-set. -/
theorem univ_real : IsCountableInterOfDenseOpen (Set.univ : Set ℝ) :=
  ⟨∅, Set.countable_empty, by simp, by simp⟩

/-- In `ℚ` (not a Baire space) the empty set is residual: it is the intersection of the
countably many dense open sets `ℚ \ {q}`.
Catalogue: qt-def-residual-set. -/
theorem empty_rat : IsCountableInterOfDenseOpen (∅ : Set ℚ) := by
  refine ⟨Set.range fun q : ℚ => ({q}ᶜ : Set ℚ), Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨isOpen_compl_singleton, dense_compl_singleton q⟩
  · ext x
    simp only [Set.mem_empty_iff_false, false_iff, Set.sInter_range, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_singleton_iff, not_forall, not_not]
    exact ⟨x, rfl⟩

/-- In `ℝ` (a Baire space) the empty set is not residual.
Catalogue: qt-def-residual-set. -/
theorem not_empty_real : ¬ IsCountableInterOfDenseOpen (∅ : Set ℝ) := by
  rintro ⟨T, hTc, hT, hs⟩
  have hd : Dense (⋂₀ T) :=
    dense_sInter_of_isOpen (fun t ht => (hT t ht).1) hTc (fun t ht => (hT t ht).2)
  rw [← hs] at hd
  exact Set.not_nonempty_empty hd.nonempty

/-- In the chain `0 < 1 < 2` with the upper set topology, the only dense open sets are `{2}`,
`{1, 2}` and the whole space; `{0, 2}` contains `{2}`, so it is in Mathlib's filter `residual`,
but it is not an upper set, hence not an intersection of open sets.
Catalogue: qt-def-residual-set. -/
theorem mem_residual_and_not_chain :
    ({toUpperSet 0, toUpperSet 2} : Set (Topology.WithUpperSet (Fin 3))) ∈ residual _ ∧
      ¬ IsCountableInterOfDenseOpen
        ({toUpperSet 0, toUpperSet 2} : Set (Topology.WithUpperSet (Fin 3))) := by
  constructor
  · rw [mem_residual_iff]
    refine ⟨{{toUpperSet 2}}, ?_, ?_, Set.countable_singleton _, ?_⟩
    · rintro t rfl
      rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
      intro a b hab ha
      rw [Set.mem_singleton_iff] at ha ⊢
      subst ha
      obtain ⟨b, rfl⟩ := toUpperSet.surjective b
      rw [toUpperSet_le_iff] at hab
      rw [toUpperSet_inj]
      revert b
      decide
    · rintro t rfl
      rw [dense_iff_closure_eq, Topology.IsUpperSet.closure_singleton]
      refine Set.eq_univ_of_forall fun y => ?_
      obtain ⟨y, rfl⟩ := toUpperSet.surjective y
      rw [Set.mem_Iic, toUpperSet_le_iff]
      revert y
      decide
    · simp
  · rintro ⟨T, -, hT, hs⟩
    have hU : IsUpperSet (⋂₀ T) :=
      isUpperSet_sInter fun t ht => Topology.IsUpperSet.isOpen_iff_isUpperSet.1 (hT t ht).1
    rw [← hs] at hU
    have h1 := hU (show toUpperSet (0 : Fin 3) ≤ toUpperSet 1 from toUpperSet_le_iff.2 (by decide))
      (Or.inl rfl)
    rcases h1 with h | h
    · exact absurd (toUpperSet_inj.1 h) (by decide)
    · exact absurd (toUpperSet_inj.1 (Set.mem_singleton_iff.1 h)) (by decide)

end IsCountableInterOfDenseOpen.Sanity

namespace CategoryTheory.MonoidalGenerators.Sanity

open Limits

universe v u v₁ u₁ v₂ u₂

/-- Schommer-Pries's cofinal functor (Definition 3.24) is Mathlib's `Functor.Initial`: `F` is
cofinal iff for every `d` the over category `(F ↓ d)` (objects `e` with `F e ⟶ d`, Mathlib's
`CostructuredArrow F d`) is nonempty and connected.
Catalogue: qt-def-cofinal-functor-2. -/
theorem initial_iff_forall_nonempty_isPreconnected {E : Type u₁} [Category.{v₁} E]
    {D : Type u₂} [Category.{v₂} D] (F : E ⥤ D) :
    Functor.Initial F ↔
      ∀ d : D, Nonempty (CostructuredArrow F d) ∧ IsPreconnected (CostructuredArrow F d) :=
  ⟨fun _ _ => ⟨inferInstance, inferInstance⟩,
    fun h => ⟨fun d => { toIsPreconnected := (h d).2, is_nonempty := (h d).1 }⟩⟩

/-- The identity functor is cofinal.
Catalogue: qt-def-cofinal-functor-2. -/
theorem initial_id (C : Type u) [Category.{v} C] : Functor.Initial (𝟭 C) :=
  inferInstance

/-- Teleman's tensor structure is the package `[Preadditive C] [Linear k C]
[SymmetricCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]`: under it the braiding
is symmetric, and whiskering (hence `⊗`) is additive and `k`-linear in each variable, the
⸢bilinearity of ⊗⸣ that a bare symmetric monoidal category such as a bordism category lacks.
Catalogue: qt-def-tensor-structure. -/
theorem symmetricCategory_linear_monoidalLinear_bilinear {k : Type u₁} [CommRing k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (X Y : C) {W Z : C} (f g : W ⟶ Z) (r : k) :
    X ◁ (f + g) = X ◁ f + X ◁ g ∧ (f + g) ▷ X = f ▷ X + g ▷ X ∧
      X ◁ (r • f) = r • (X ◁ f) ∧ (r • f) ▷ X = r • (f ▷ X) ∧
      (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  ⟨MonoidalPreadditive.whiskerLeft_add f g, MonoidalPreadditive.add_whiskerRight f g,
    MonoidalLinear.whiskerLeft_smul X r f, MonoidalLinear.smul_whiskerRight r f X,
    SymmetricCategory.symmetry X Y⟩

/-- Teleman's example `(Vect, ⊗)`: the category of `k`-modules carries a tensor structure.
Catalogue: qt-def-tensor-structure. -/
theorem moduleCat_symmetricCategory_linear_monoidalLinear (k : Type u) [CommRing k] :
    Nonempty (SymmetricCategory (ModuleCat.{u} k)) ∧ Nonempty (Linear k (ModuleCat.{u} k)) ∧
      MonoidalPreadditive (ModuleCat.{u} k) ∧ MonoidalLinear k (ModuleCat.{u} k) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance, inferInstance⟩

/-- Kock's diagrammatic composite `fg` (first `f`, then `g`) is `CategoryStruct.comp f g`,
and his postfix application `xf` is the pipeline `x |> f`: `x (fg) = (x f) g`. On `ℕ`, first
the successor and then doubling sends `1` to `4` (the other order would give `3`).
Catalogue: qt-not-left-to-right-composition-and-function-application-conventio. -/
theorem comp_apply_eq_pipe :
    (∀ {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X),
        CategoryStruct.comp f g x = ((x |> f) |> g)) ∧
      CategoryStruct.comp (TypeCat.ofHom Nat.succ) (TypeCat.ofHom (2 * ·)) (1 : ℕ) = 4 :=
  ⟨fun _ _ _ => rfl, rfl⟩

/-- Kock's `A^n = A ⊗ ⋯ ⊗ A` (`n` factors) is `TensorPower R n A`: `A^0` is the unit `R`
(no circles) and `A^(n+1) ≅ A^n ⊗ A`, one more factor for one more circle.
Catalogue: qt-not-tensor-power-notation-a-n. -/
theorem tensorPower_zero_succ (R : Type u) (A : Type v) [CommSemiring R] [AddCommMonoid A]
    [Module R A] :
    Nonempty (TensorPower R 0 A ≃ₗ[R] R) ∧
      ∀ n : ℕ, Nonempty (TensorPower R (n + 1) A ≃ₗ[R] TensorProduct R (TensorPower R n A) A) :=
  ⟨⟨PiTensorProduct.isEmptyEquiv (Fin 0)⟩, fun n =>
    ⟨(TensorPower.mulEquiv (n := n) (m := 1)).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl R _) (PiTensorProduct.subsingletonEquiv 0)⟩⟩

/-- Schommer-Pries's `K = (* ← * → *)` is `WalkingSpan`: exactly the three objects `zero`,
`left`, `right`, one arrow `zero ⟶ left` and one `zero ⟶ right`, no other non-identity
arrows, and a pushout of `f`, `g` is a colimit of `span f g : WalkingSpan ⥤ C`.
Catalogue: qt-not-walking-span-pushout-shape-category. -/
theorem walkingSpan_three_objects_two_arrows :
    (∀ j : WalkingSpan, j = WalkingSpan.zero ∨ j = WalkingSpan.left ∨ j = WalkingSpan.right) ∧
      Nonempty (WalkingSpan.zero ⟶ WalkingSpan.left) ∧
      Nonempty (WalkingSpan.zero ⟶ WalkingSpan.right) ∧
      IsEmpty (WalkingSpan.left ⟶ WalkingSpan.zero) ∧
      IsEmpty (WalkingSpan.right ⟶ WalkingSpan.zero) ∧
      IsEmpty (WalkingSpan.left ⟶ WalkingSpan.right) ∧
      IsEmpty (WalkingSpan.right ⟶ WalkingSpan.left) ∧
      (∀ j j' : WalkingSpan, Subsingleton (j ⟶ j')) ∧
      ∀ {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z),
        HasPushout f g ↔ HasColimit (span f g) := by
  refine ⟨?_, ⟨WalkingSpan.Hom.fst⟩, ⟨WalkingSpan.Hom.snd⟩, ⟨fun f => by cases f⟩,
    ⟨fun f => by cases f⟩, ⟨fun f => by cases f⟩, ⟨fun f => by cases f⟩,
    fun _ _ => inferInstance, fun _ _ => Iff.rfl⟩
  rintro (_ | ⟨_ | _⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

end CategoryTheory.MonoidalGenerators.Sanity

namespace CategoryTheory.MonoidalGenerators.Sanity

open Limits

universe w₁ w₂

/-- For every `x : ℕ`, the diagrammatic composite of the successor followed by doubling sends `x`
to `2 * x + 2`, and it differs at every `x` from the composite in the other order, which gives
`2 * x + 1`: the composite `f ≫ g` applies `f` first.
Catalogue: qt-not-left-to-right-composition-and-function-application-conventio. -/
theorem comp_succ_double_apply (x : ℕ) :
    (TypeCat.ofHom Nat.succ ≫ TypeCat.ofHom (2 * ·)) x = 2 * x + 2 ∧
      (TypeCat.ofHom Nat.succ ≫ TypeCat.ofHom (2 * ·)) x ≠
        (TypeCat.ofHom (2 * ·) ≫ TypeCat.ofHom Nat.succ) x := by
  simp only [types_comp_apply, TypeCat.ofHom_apply]
  omega

/-- Kock's postfix application of a diagrammatic composite, on lists: `l (fg)`, with `f` the
reversal and `g` the prefix of length one, is the list holding the last entry of `l` (empty if
`l` is); the other order would keep the first entry instead.
Catalogue: qt-not-left-to-right-composition-and-function-application-conventio. -/
theorem pipe_reverse_take_one (l : List ℕ) :
    (l |> (TypeCat.ofHom List.reverse ≫ TypeCat.ofHom (List.take 1))) = l.getLast?.toList := by
  simp [List.take_one, List.head?_reverse]

/-- Kock's `A^3` for `A = ℚ²` has dimension `2 ^ 3 = 8` (a basis is given by the pure tensors of
basis vectors), not `3 * 2 = 6` as the cartesian power `A × A × A` would.
Catalogue: qt-not-tensor-power-notation-a-n. -/
theorem finrank_tensorPower_three_rat_two :
    Module.finrank ℚ (TensorPower ℚ 3 (Fin 2 → ℚ)) = 8 := by
  rw [Module.finrank_eq_card_basis
    (Basis.piTensorProduct fun _ : Fin 3 => Pi.basisFun ℚ (Fin 2))]
  simp

/-- The pure tensor `a ⊗ ⋯ ⊗ a` (`n` factors) in Kock's `A^n` is homogeneous of degree `n`:
scaling `a` by `r` scales it by `r ^ n`.
Catalogue: qt-not-tensor-power-notation-a-n. -/
theorem tprod_smul_const (R : Type w₁) (A : Type w₂) [CommSemiring R] [AddCommMonoid A]
    [Module R A] (n : ℕ) (r : R) (a : A) :
    (PiTensorProduct.tprod R (fun _ : Fin n => r • a) : TensorPower R n A) =
      r ^ n • (PiTensorProduct.tprod R (fun _ : Fin n => a) : TensorPower R n A) := by
  have h := (PiTensorProduct.tprod R).map_smul_univ (fun _ : Fin n => r) (fun _ : Fin n => a)
  simpa using h

/-- In `K = (* ← * → *)` the object `zero` maps to every object, and no object receives arrows
from every object: `zero` is initial and `K` has no terminal object.
Catalogue: qt-not-walking-span-pushout-shape-category. -/
theorem walkingSpan_zero_initial_no_terminal :
    (∀ j : WalkingSpan, Nonempty (WalkingSpan.zero ⟶ j)) ∧
      ∀ j : WalkingSpan, ∃ j' : WalkingSpan, IsEmpty (j' ⟶ j) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨_ | _⟩)
    · exact ⟨𝟙 _⟩
    · exact ⟨WalkingSpan.Hom.fst⟩
    · exact ⟨WalkingSpan.Hom.snd⟩
  · rintro (_ | ⟨_ | _⟩)
    · exact ⟨WalkingSpan.left, ⟨fun f => by cases f⟩⟩
    · exact ⟨WalkingSpan.right, ⟨fun f => by cases f⟩⟩
    · exact ⟨WalkingSpan.left, ⟨fun f => by cases f⟩⟩

/-- In `Type`, take the span `Bool ← * → Bool` with both arrows picking `true`. Every cocone over
it has legs that agree at `true`, the image of the apex `zero`; and some cocone has legs that
differ at `false`: the legs from `left` and `right` are glued along `zero` alone.
Catalogue: qt-not-walking-span-pushout-shape-category. -/
theorem pushoutCocone_glued_along_zero_only :
    (∀ c : PushoutCocone (TypeCat.ofHom fun _ : PUnit.{1} => true)
        (TypeCat.ofHom fun _ : PUnit.{1} => true), c.inl true = c.inr true) ∧
      ∃ c : PushoutCocone (TypeCat.ofHom fun _ : PUnit.{1} => true)
        (TypeCat.ofHom fun _ : PUnit.{1} => true), c.inl false ≠ c.inr false := by
  refine ⟨fun c => ?_, ?_⟩
  · have h := congrArg (fun k => k PUnit.unit) c.condition
    simpa using h
  · refine ⟨PushoutCocone.mk (W := Option Bool)
      (TypeCat.ofHom fun b => if b then none else some false)
      (TypeCat.ofHom fun b => if b then none else some true) ?_, ?_⟩
    · ext
      simp
    · change (some false : Option Bool) ≠ some true
      simp

end CategoryTheory.MonoidalGenerators.Sanity
