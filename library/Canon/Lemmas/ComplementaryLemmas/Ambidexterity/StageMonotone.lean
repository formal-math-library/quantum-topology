import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.UnitCounitStages

/-!
# The units of ambidexterity do not depend on the stage

Let `q` be a Beck–Chevalley fibration over a quasicategory with base-change data.  If the recursion
gives a unit `μ_f` for `f` at a stage, then it gives the same one at all later stages.  So `μ_f` and
`ν_f` can be read off at every stage at which they are defined.

## Main results

* `ComplementaryLemmas.unitAux_eq_of_le`, `ComplementaryLemmas.counitAux_eq_of_le`: later stages.
* `ComplementaryLemmas.nu_eq_of_counitAux`, `ComplementaryLemmas.mu_eq_of_unitAux`: `ν_f` and `μ_f`.
-/

universe u

open CategoryTheory Bicategory Simplicial SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatMonotone (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- Adjunctions between the same 1-morphisms with the same counit have the same unit. -/
theorem unit_eq_of_counit_eq {B : Type*} [Bicategory B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}
    {A A' : Bicategory.Adjunction l r} (h : A.counit = A'.counit) : A.unit = A'.unit := by
  have key : A.homEquiv₂ (λ_ l).hom = A'.homEquiv₂ (λ_ l).hom := by
    apply A.homEquiv₂.symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv₂_symm_apply, h,
      ← Adjunction.homEquiv₂_symm_apply, Equiv.symm_apply_apply]
  rw [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₂_apply] at key
  simpa using key

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q]

/-- If there is a unit for `f` at stage `k + 1`, then condition (∗) holds at stage `k`. -/
theorem isAmbiStep_of_unitAux {D : BaseChangeData q} {k : ℕ} {x y : X _⦋0⦌} {f : SSet.Edge x y}
    {m : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push} (hm : D.unitAux (k + 1) f = some m) :
    D.IsAmbiStep (D.unitAux k) f := by
  by_contra h
  have e : D.unitAux (k + 1) f = none := dif_neg h
  cases e.symm.trans hm

variable [Quasicategory X] (D : BaseChangeData q)

/-- For an equivalence `f`, the transformation `ν_f` of the first stage is the counit of an
adjunction `f^* ⊣ f_!`. -/
theorem hasCounit_zero {x y : X _⦋0⦌} {f : SSet.Edge x y} (hf : Nonempty f.InvStruct) :
    D.HasCounit (D.unitAux 0) f := by
  have h := nonempty_invStruct_diagonal (D.kernelPair f).isPullback (D.kernelPair f).diag₁ hf
  have := D.isIso_counit _ h
  obtain ⟨_, _⟩ := isIso_unit_and_counit D.isBeckChevalley.2.1 D.isBeckChevalley.2.2.1 (D.adj f) hf
  obtain ⟨A, -, hA⟩ := exists_adjunction_of_isIso (D.adj f).adj
  refine ⟨_, dif_pos h, A, hA.trans (IsIso.inv_eq_of_hom_inv_id ?_)⟩
  exact (counitOfDiag_inverse D f _ (IsIso.inv_hom_id _) (IsIso.hom_inv_id _)).2

/-- The unit of a stage is the unit of the next stage. -/
theorem unitAux_succ (k : ℕ) : ∀ {x y : X _⦋0⦌} {f : SSet.Edge x y}
    {m : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push}, D.unitAux k f = some m →
      D.unitAux (k + 1) f = some m := by
  induction k with
  | zero =>
    intro x y f m hm
    have hf : Nonempty f.InvStruct := by
      by_contra h
      have e : D.unitAux 0 f = none := dif_neg h
      cases e.symm.trans hm
    have h : D.IsAmbiStep (D.unitAux 0) f := ⟨hasCounit_zero D hf, fun _ _ _ _ _ _ _ _ hσ =>
      hasCounit_zero D (nonempty_invStruct_of_isPullbackSquare hσ hf)⟩
    have e : D.unitAux 1 f = some (Classical.choose (Classical.choose_spec h.1).2).unit :=
      dif_pos h
    refine e.trans (congrArg some ?_)
    have := D.isIso_counit f hf
    exact (IsIso.eq_inv_of_inv_hom_id (unitAux_inverse_counit D 1 f hf e).1).trans
      (IsIso.eq_inv_of_inv_hom_id (unitAux_inverse_counit D 0 f hf hm).1).symm
  | succ k ih =>
    intro x y f m hm
    have transfer {x y : X _⦋0⦌} {f : SSet.Edge x y} : D.HasCounit (D.unitAux k) f →
        D.HasCounit (D.unitAux (k + 1)) f := fun ⟨n, hn, A, hA⟩ => ⟨n, ih hn, A, hA⟩
    have h := isAmbiStep_of_unitAux hm
    have h' : D.IsAmbiStep (D.unitAux (k + 1)) f :=
      ⟨transfer h.1, fun _ _ _ _ _ _ τ₁ τ₂ hσ => transfer (h.2 τ₁ τ₂ hσ)⟩
    have e : D.unitAux (k + 1 + 1) f =
        some (Classical.choose (Classical.choose_spec h'.1).2).unit := dif_pos h'
    obtain ⟨A, n, rfl, hn, hA⟩ := exists_adjunction_of_unitAux D k f hm
    obtain ⟨A', n', hA', hn', hA''⟩ := exists_adjunction_of_unitAux D (k + 1) f e
    obtain rfl := Option.some.inj ((ih hn).symm.trans hn')
    rw [e, ← hA', unit_eq_of_counit_eq (hA''.trans hA.symm)]

/-- The unit of a stage is the unit of every later stage. -/
theorem unitAux_eq_of_le {k l : ℕ} (h : k ≤ l) {x y : X _⦋0⦌} {f : SSet.Edge x y}
    {m : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push} (hm : D.unitAux k f = some m) :
    D.unitAux l f = some m := by
  induction l, h using Nat.le_induction with
  | base => exact hm
  | succ l _ ih => exact unitAux_succ D l ih

/-- The transformation `ν_f` of a stage is that of every later stage. -/
theorem counitAux_eq_of_le {k l : ℕ} (h : k ≤ l) {x y : X _⦋0⦌} {f : SSet.Edge x y}
    {n : (D.adj f).push ≫ (D.adj f).pull ⟶ 𝟙 _} (hn : D.counitAux k f = some n) :
    D.counitAux l f = some n := by
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hn
  exact Option.map_eq_some_iff.2 ⟨m, unitAux_eq_of_le D h hm, rfl⟩

/-- `ν_f` can be read off at every stage. -/
theorem nu_eq_of_counitAux {k : ℕ} {x y : X _⦋0⦌} {f : SSet.Edge x y}
    {n : (D.adj f).push ≫ (D.adj f).pull ⟶ 𝟙 _} (hn : D.counitAux k f = some n)
    (hf : D.IsWeaklyAmbidextrous f) : D.nu f hf = n := by
  have h : ∃ k, (D.counitAux k f).isSome := ⟨_, hf.choose_spec.2⟩
  have h₁ : D.counitAux (Nat.find h) f = some (D.nu f hf) := (Option.some_get _).symm
  exact Option.some.inj ((counitAux_eq_of_le D (le_max_left _ k) h₁).symm.trans
    (counitAux_eq_of_le D (le_max_right _ k) hn))

/-- `μ_f` can be read off at every stage. -/
theorem mu_eq_of_unitAux (D : BaseChange q) {k : ℕ} {x y : X _⦋0⦌} {f : SSet.Edge x y}
    {m : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push} (hm : D.unitAux k f = some m)
    (hf : D.IsAmbidextrous f) : D.mu f hf = m := by
  have h : ∃ k, (D.unitAux k f).isSome := ⟨_, hf.choose_spec.2⟩
  have h₁ : D.unitAux (Nat.find h) f = some (D.mu f hf) := (Option.some_get _).symm
  exact Option.some.inj ((unitAux_eq_of_le D.toBaseChangeData (le_max_left _ k) h₁).symm.trans
    (unitAux_eq_of_le D.toBaseChangeData (le_max_right _ k) hm))

end ComplementaryLemmas
