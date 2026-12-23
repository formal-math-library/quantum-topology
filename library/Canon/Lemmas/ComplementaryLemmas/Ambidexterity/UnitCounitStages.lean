import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.BaseChangeExists
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.UnitOfDiagonal

/-!
# The transformation `ν_f` of a `0`-truncated morphism is a retraction of the unit

Let `q` be a Beck–Chevalley fibration over a quasicategory with base-change data. For an equivalence
`f` the unit `μ_f` is inverse to the counit of `f_! ⊣ f^*` at every stage at which it is defined. If
the diagonal of `f` is a monomorphism, that is, the diagonal of the diagonal is an equivalence, then
the unit `id ⟶ f^* f_!` followed by `ν_f : f^* f_! ⟶ id` is the identity, at every stage.

## Main results

* `ComplementaryLemmas.unitAux_inverse_counit`, `ComplementaryLemmas.unit_comp_nu`.
-/

universe u

open CategoryTheory Bicategory Simplicial SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatStages (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] (D : BaseChangeData q) {x y : X _⦋0⦌}

/-- Beyond the first stage, the unit `μ_f` belongs to an adjunction `f^* ⊣ f_!` whose counit is
defined by the unit for the diagonal at the stage before. -/
theorem exists_adjunction_of_unitAux (k : ℕ) (f : Edge x y)
    {m : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push} (hm : D.unitAux (k + 1) f = some m) :
    ∃ (A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push)
      (m' : 𝟙 _ ⟶ (D.adj (D.kernelPair f).diag).pull ≫ (D.adj (D.kernelPair f).diag).push),
      A.unit = m ∧ D.unitAux k (D.kernelPair f).diag = some m' ∧
        A.counit = D.counitOfDiag f m' := by
  by_cases h : D.IsAmbiStep (D.unitAux k) f
  · have e : D.unitAux (k + 1) f =
        some (Classical.choose (Classical.choose_spec h.1).2).unit := dif_pos h
    exact ⟨_, _, Option.some.inj (e.symm.trans hm), (Classical.choose_spec h.1).1,
      Classical.choose_spec (Classical.choose_spec h.1).2⟩
  · have e : D.unitAux (k + 1) f = none := dif_neg h
    cases e.symm.trans hm

variable [Quasicategory X]

/-- If the counit of the diagonal of `f` followed by `μ` is the identity, then the unit `id ⟶ f^*
f_!` followed by the transformation that `μ` defines is the identity. -/
theorem unit_comp_counitOfDiag (f : Edge x y)
    (μ : 𝟙 _ ⟶ (D.adj (D.kernelPair f).diag).pull ≫ (D.adj (D.kernelPair f).diag).push)
    (hμ : (D.adj (D.kernelPair f).diag).adj.counit ≫ μ = 𝟙 _) :
    (D.adj f).adj.unit ≫ D.counitOfDiag f μ = 𝟙 _ := by
  obtain ⟨k, ⟨t₁, a₀, a₁, a₂, a₃⟩, t₂, b₀, b₁, b₂, b₃⟩ := (D.kernelPair f).isDiagonal
  have := D.isIso_beckChevalley _ _ (D.kernelPair f).isPullback
  exact unit_comp_of_diagonal (D.adj f).adj (D.adj (D.kernelPair f).π₁).adj
    (D.adj (D.kernelPair f).diag).adj (D.adj (.id x)).adj (D.pullId x) (D.comp k)
    (D.comp (.idComp f)) (D.comp (D.kernelPair f).τ₁) (D.comp (D.kernelPair f).τ₂)
    (D.comp (D.kernelPair f).diag₁) (D.comp (D.kernelPair f).diag₂)
    (IsPullbackComparison.cocycle (τ₁ := .idComp f) t₁ a₀ a₁ a₂ a₃ (D.isPullbackComparison_comp _)
      (D.isPullbackComparison_comp _) (D.isPullbackComparison_comp _)
      (D.isPullbackComparison_comp _))
    (IsPullbackComparison.cocycle (τ₁ := .idComp f) t₂ b₀ b₁ b₂ b₃ (D.isPullbackComparison_comp _)
      (D.isPullbackComparison_comp _) (D.isPullbackComparison_comp _)
      (D.isPullbackComparison_comp _)) μ hμ rfl

/-- For an equivalence `f`, the unit `μ_f` is inverse to the counit of `f_! ⊣ f^*` at every stage.
-/
theorem unitAux_inverse_counit (k : ℕ) : ∀ {x y : X _⦋0⦌} (f : Edge x y), Nonempty f.InvStruct →
    ∀ {m : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push}, D.unitAux k f = some m →
      m ≫ (D.adj f).adj.counit = 𝟙 _ ∧ (D.adj f).adj.counit ≫ m = 𝟙 _ := by
  induction k with
  | zero =>
    intro x y f hf m hm
    have := D.isIso_counit f hf
    have e : D.unitAux 0 f = some (inv (D.adj f).adj.counit) := dif_pos hf
    obtain rfl := Option.some.inj (e.symm.trans hm)
    exact ⟨IsIso.inv_hom_id _, IsIso.hom_inv_id _⟩
  | succ k ih =>
    intro x y f hf m hm
    obtain ⟨A, m', rfl, hm', hA⟩ := exists_adjunction_of_unitAux D k f hm
    obtain ⟨h₁, h₂⟩ := ih _ (nonempty_invStruct_diagonal (D.kernelPair f).isPullback
      (D.kernelPair f).diag₁ hf) hm'
    have h := counit_comp_unit_of_inverse (D.adj f).adj A
      ((congrArg (· ≫ (D.adj f).adj.unit) hA).trans (counitOfDiag_inverse D f m' h₁ h₂).1)
    have := D.isIso_counit f hf
    refine ⟨?_, h⟩
    rw [← IsIso.inv_eq_of_hom_inv_id h]
    exact IsIso.inv_hom_id _

/-- For a monomorphism `f`, the counit of `f_! ⊣ f^*` followed by `μ_f` is the identity of `f_!
f^*`. -/
theorem counit_comp_unitAux (k : ℕ) (f : Edge x y) (hf : Nonempty (D.kernelPair f).diag.InvStruct)
    {m : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push} (hm : D.unitAux k f = some m) :
    (D.adj f).adj.counit ≫ m = 𝟙 _ := by
  cases k with
  | zero =>
    by_cases h : Nonempty f.InvStruct
    · exact (unitAux_inverse_counit D 0 f h hm).2
    · have e : D.unitAux 0 f = none := dif_neg h
      cases e.symm.trans hm
  | succ k =>
    obtain ⟨A, m', rfl, hm', hA⟩ := exists_adjunction_of_unitAux D k f hm
    obtain ⟨h₁, h₂⟩ := unitAux_inverse_counit D k _ hf hm'
    exact counit_comp_unit_of_inverse (D.adj f).adj A
      ((congrArg (· ≫ (D.adj f).adj.unit) hA).trans (counitOfDiag_inverse D f m' h₁ h₂).1)

/-- If the diagonal of `f` is a monomorphism, the unit `id ⟶ f^* f_!` followed by `ν_f` is the
identity, at every stage. -/
theorem unit_comp_counitAux (k : ℕ) (f : Edge x y)
    (hf : Nonempty (D.kernelPair (D.kernelPair f).diag).diag.InvStruct)
    {ν : (D.adj f).push ≫ (D.adj f).pull ⟶ 𝟙 _} (hν : D.counitAux k f = some ν) :
    (D.adj f).adj.unit ≫ ν = 𝟙 _ := by
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hν
  exact unit_comp_counitOfDiag D f m (counit_comp_unitAux D k _ hf hm)

/-- **If the diagonal of `f` is a monomorphism, the unit `id ⟶ f^* f_!` followed by `ν_f` is the
identity.** -/
theorem unit_comp_nu (f : Edge x y)
    (hf : Nonempty (D.kernelPair (D.kernelPair f).diag).diag.InvStruct)
    (h : D.IsWeaklyAmbidextrous f) : (D.adj f).adj.unit ≫ D.nu f h = 𝟙 _ :=
  unit_comp_counitAux D _ f hf (Option.some_get _).symm

/-- If the diagonal of `f` is a monomorphism, every unit `μ_f` belongs to an adjunction `f^* ⊣ f_!`
whose counit is a retraction of the unit `id ⟶ f^* f_!`. -/
theorem exists_adjunction_retraction (k : ℕ) (f : Edge x y)
    (hf : Nonempty (D.kernelPair (D.kernelPair f).diag).diag.InvStruct)
    {m : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push} (hm : D.unitAux k f = some m) :
    ∃ A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push,
      A.unit = m ∧ (D.adj f).adj.unit ≫ A.counit = 𝟙 _ := by
  cases k with
  | zero =>
    by_cases h : Nonempty f.InvStruct
    · obtain ⟨_, _⟩ := isIso_unit_and_counit D.isBeckChevalley.2.1 D.isBeckChevalley.2.2.1
        (D.adj f) h
      obtain ⟨A, h₁, h₂⟩ := exists_adjunction_of_isIso (D.adj f).adj
      refine ⟨A, h₁.trans ?_, (congrArg _ h₂).trans (IsIso.hom_inv_id _)⟩
      exact IsIso.inv_eq_of_hom_inv_id (unitAux_inverse_counit D 0 f h hm).2
    · have e : D.unitAux 0 f = none := dif_neg h
      cases e.symm.trans hm
  | succ k =>
    obtain ⟨A, m', h, hm', hA⟩ := exists_adjunction_of_unitAux D k f hm
    exact ⟨A, h, (congrArg _ hA).trans
      (unit_comp_counitOfDiag D f m' (counit_comp_unitAux D k _ hf hm'))⟩

end ComplementaryLemmas
