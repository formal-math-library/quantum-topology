import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.BeckChevalleyIso
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Diagonal
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.DiagonalUnit
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.EquivalenceCounit

/-!
# Base-change data exist

Let `q : C ⟶ X` be a Beck–Chevalley fibration over an ∞-category that admits pullbacks.  Adjunctions
`f_! ⊣ f^*` and kernel pairs exist for all edges of `X`, and every choice of them is part of exactly one
`SSet.BaseChange q`: the comparisons `h^* ≅ f^* g^*` and `id^* ≅ id` exist and are unique, the
transformations `BC[σ]` of pullback squares are invertible, and so are the counits of equivalences.

## Main results

* `ComplementaryLemmas.existsUnique_baseChange`: the data are determined by the choices.
* `ComplementaryLemmas.nonempty_baseChange`: every Beck–Chevalley fibration has base-change data.
* `ComplementaryLemmas.nu_inverse_unit`: for an equivalence `f`, `ν_f` is inverse to the unit.
-/

universe u

open CategoryTheory Bicategory Simplicial SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatExists (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q]

/-- **Every choice of adjunctions and kernel pairs is part of base-change data.** -/
theorem exists_baseChangeData (hq : IsBeckChevalleyFibration q)
    (adj : ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), FiberAdjunction q f)
    (kernelPair : ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), KernelPair f) :
    ∃ D : BaseChangeData q, D.adj = adj ∧ D.kernelPair = kernelPair :=
  ⟨{  isBeckChevalley := hq
      adj := adj
      comp := fun _ _ _ _ _ _ τ => (exists_isPullbackComparison τ _ _ _).choose
      isPullbackComparison_comp := fun _ _ _ _ _ _ τ =>
        (exists_isPullbackComparison τ _ _ _).choose_spec
      pullId := fun _ => (exists_isPullbackUnit _).choose
      isPullbackUnit_pullId := fun _ => (exists_isPullbackUnit _).choose_spec
      kernelPair := kernelPair
      isIso_beckChevalley := fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ hσ => isIso_beckChevalley hq hσ
        (exists_isPullbackComparison τ₁ _ _ _).choose_spec
        (exists_isPullbackComparison τ₂ _ _ _).choose_spec
      isIso_counit := fun _ _ f hf => (isIso_unit_and_counit hq.2.1 hq.2.2.1 (adj f) hf).2 },
    rfl, rfl⟩

variable [Quasicategory X]

/-- A pullback square of an edge along itself gives a kernel pair with diagonal. -/
theorem nonempty_kernelPair {p x y : X _⦋0⦌} {f : Edge x y} {π₁ π₂ : Edge p x} {h : Edge p y}
    {τ₁ : Edge.CompStruct π₁ f h} {τ₂ : Edge.CompStruct π₂ f h} (hp : IsPullbackSquare τ₁ τ₂) :
    Nonempty (KernelPair f) := by
  obtain ⟨δ, d₁, d₂, k, t₁, t₂, h₁, h₂⟩ := exists_diagonal hp
  exact ⟨⟨p, π₁, π₂, h, τ₁, τ₂, hp, δ, d₁, d₂, k, ⟨t₁, h₁⟩, t₂, h₂⟩⟩

variable (hX : ∀ ⦃x y'' y : X _⦋0⦌⦄ (f : Edge x y) (g : Edge y'' y),
  ∃ (x'' : X _⦋0⦌) (f'' : Edge x'' y'') (g'' : Edge x'' x) (h : Edge x'' y)
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h), IsPullbackSquare τ₁ τ₂)

include hX

/-- **Base-change data amount to the choice of adjunctions and kernel pairs.** -/
theorem existsUnique_baseChange (hq : IsBeckChevalleyFibration q)
    (adj : ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), FiberAdjunction q f)
    (kernelPair : ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), KernelPair f) :
    ∃! D : BaseChange q, D.adj = adj ∧ D.kernelPair = kernelPair := by
  obtain ⟨D, hD⟩ := exists_baseChangeData hq adj kernelPair
  refine ⟨⟨D, inferInstance, hX⟩, hD, ?_⟩
  rintro ⟨⟨b', adj', comp', hc', pullId', hp', kp', i₁', i₂'⟩, h₁, h₂⟩ ⟨rfl, rfl⟩
  obtain ⟨b, adj, comp, hc, pullId, hp, kp, i₁, i₂⟩ := D
  obtain ⟨rfl, rfl⟩ := hD
  obtain rfl : @comp = @comp' := by
    funext x y z f g h τ
    exact Iso.ext ((hc τ).unique (hc' τ))
  obtain rfl : pullId = pullId' := funext fun x => Iso.ext ((hp x).unique (hp' x))
  rfl

/-- **Every Beck–Chevalley fibration over an ∞-category with pullbacks has base-change data.** -/
theorem nonempty_baseChange (hq : IsBeckChevalleyFibration q) : Nonempty (BaseChange q) := by
  have adj : ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), Nonempty (FiberAdjunction q f) := fun _ _ f =>
    nonempty_fiberAdjunction f hq.2.1 hq.2.2.1
  have kp : ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), Nonempty (KernelPair f) := fun _ _ f => by
    obtain ⟨_, _, _, _, _, _, h⟩ := hX f f
    exact nonempty_kernelPair h
  obtain ⟨D, -⟩ := existsUnique_baseChange hX hq (fun _ _ f => (adj f).some) fun _ _ f => (kp f).some
  exact ⟨D⟩

omit hX

variable (D : BaseChangeData q) {x y : X _⦋0⦌} (f : Edge x y)

/-- **For an equivalence `f`, the transformation `ν_f : f^* f_! ⟶ id` is inverse to the unit.** -/
theorem nu_inverse_unit (hf : D.IsWeaklyAmbidextrous f) (I : Nonempty (Edge.InvStruct f)) :
    D.nu f hf ≫ (D.adj f).adj.unit = 𝟙 _ ∧ (D.adj f).adj.unit ≫ D.nu f hf = 𝟙 _ := by
  have hδ : Nonempty (Edge.InvStruct (D.kernelPair f).diag) :=
    nonempty_invStruct_diagonal (D.kernelPair f).isPullback (D.kernelPair f).diag₁ I
  have := D.isIso_counit _ hδ
  have h₀ : D.counitAux 0 f = some (D.counitOfDiag f (inv (D.adj (D.kernelPair f).diag).adj.counit)) :=
    congrArg (Option.map (D.counitOfDiag f)) (dif_pos hδ)
  have key : ∀ k (hk : (D.counitAux k f).isSome = true), k = 0 → (D.counitAux k f).get hk =
      D.counitOfDiag f (inv (D.adj (D.kernelPair f).diag).adj.counit) := by
    rintro _ hk rfl
    simp [h₀]
  have hν : D.nu f hf = D.counitOfDiag f (inv (D.adj (D.kernelPair f).diag).adj.counit) :=
    key _ _ ((Nat.find_eq_zero _).2 (by simp [h₀]))
  rw [hν]
  exact counitOfDiag_inverse D f _ (IsIso.inv_hom_id _) (IsIso.hom_inv_id _)

end ComplementaryLemmas
