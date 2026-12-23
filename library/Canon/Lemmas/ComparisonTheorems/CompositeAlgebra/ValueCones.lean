import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.KanExtension

/-!
# The cones of an algebra at the morphisms from the corolla

The value of an algebra at a morphism `ξ` from the corolla is the cone point of a cone on the
factorisations of `ξ` into an active and a cellular morphism.  This cone factors through the fibre
over the corolla, and its shape has a first object: the factorisation through the interval that `ξ`
spans.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_isTerminal_actCell`
* `ComparisonTheorems.CompositeAlgebra.exists_factorsThrough_nerveCocone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

/-- A morphism `f` from `[1]` is an active morphism followed by the inclusion of the interval that
it spans, through which every morphism with the same end points factors. -/
theorem exists_spannedInterval {b : SimplexCategory} (f : ⦋1⦌ ⟶ b) :
    ∃ (m : SimplexCategory) (α : ⦋1⦌ ⟶ m) (ι : m ⟶ b), IsActiveMap α ∧ IsCellularMap ι ∧
      α ≫ ι = f ∧ Mono ι ∧ ∀ (c : SimplexCategory) (α' : ⦋1⦌ ⟶ c) (γ : c ⟶ b), IsActiveMap α' →
        α' ≫ γ = f → ∃ g : c ⟶ m, g ≫ ι = γ := by
  obtain ⟨x, hx⟩ : ∃ x, f.toOrderHom 0 = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, f.toOrderHom 1 = y := ⟨_, rfl⟩
  have hxy : (x : ℕ) ≤ y := hx ▸ hy ▸ f.toOrderHom.monotone (Fin.zero_le 1)
  have hyb := y.isLt
  let ι : ⦋(y : ℕ) - x⦌ ⟶ b := SimplexCategory.Hom.mk
    { toFun i := ⟨x + i, by have : (i : ℕ) < y - x + 1 := i.isLt; omega⟩
      monotone' i j hij := Fin.mk_le_mk.2 (Nat.add_le_add_left hij _) }
  let α : ⦋1⦌ ⟶ ⦋(y : ℕ) - x⦌ := SimplexCategory.Hom.mk
    { toFun := ![0, Fin.last _]
      monotone' := Fin.monotone_iff_le_succ.2 fun i => by
        obtain rfl := Subsingleton.elim i 0
        exact Fin.zero_le _ }
  have hι : ∀ i, (ι.toOrderHom i : ℕ) = x + i := fun _ => rfl
  refine ⟨_, α, ι, ⟨rfl, rfl⟩, fun i => ?_, ?_, ?_, fun c α' γ hα' hγ => ?_⟩
  · rw [hι, hι, Fin.val_succ, Fin.val_castSucc, add_assoc]
  · ext i
    fin_cases i
    · exact congrArg Fin.val hx.symm
    · refine Eq.trans ?_ (congrArg Fin.val hy.symm)
      exact Nat.add_sub_cancel' hxy
  · refine SimplexCategory.mono_iff_injective.2 fun i j hij => Fin.ext ?_
    exact Nat.add_left_cancel (congrArg Fin.val hij)
  · have h₀ : γ.toOrderHom 0 = x := by
      rw [← hx, ← hγ, ← hα'.1]
      rfl
    have h₁ : γ.toOrderHom (Fin.last _) = y := by
      rw [← hy, ← hγ, ← hα'.2]
      rfl
    have hle : ∀ i, (x : ℕ) ≤ γ.toOrderHom i ∧ (γ.toOrderHom i : ℕ) ≤ y := fun i =>
      ⟨h₀ ▸ γ.toOrderHom.monotone (Fin.zero_le i), h₁ ▸ γ.toOrderHom.monotone (Fin.le_last i)⟩
    refine ⟨SimplexCategory.Hom.mk
      { toFun i := ⟨γ.toOrderHom i - x, Nat.lt_succ_of_le (Nat.sub_le_sub_right (hle i).2 _)⟩
        monotone' i j hij := Fin.mk_le_mk.2 (Nat.sub_le_sub_right (γ.toOrderHom.monotone hij) _) },
      ?_⟩
    ext i
    exact Nat.add_sub_cancel' (hle i).1

/-- **The last factorisation.**  Among the factorisations of a morphism from the corolla into an
active and a cellular one, the one through the interval that it spans is the last. -/
theorem exists_isTerminal_actCell {n : ℕ} {I : Fin n → SimplexCategory}
    (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) : ∃ t : DeltaN.ActCell ξ, Nonempty (IsTerminal t) := by
  choose m α ι hα hι hf hm h using fun k => exists_spannedInterval (ξ k)
  have hu : ∀ {X : DeltaN.{u} n} {g g' : X ⟶ DeltaN.of m}, (∀ k, g k ≫ ι k = g' k ≫ ι k) → g = g' :=
    fun H => funext fun k => (cancel_mono (ι k)).1 (H k)
  let t : DeltaN.ActCell ξ := ⟨⟨DeltaN.of m, (α, ι)⟩, hα, hι, funext hf⟩
  have hom : ∀ a, Nonempty (a ⟶ t) := fun a => by
    choose g hg using fun k => h k _ (a.act k) (a.cell k) (a.2.1 k) (congrFun a.fac k)
    exact ⟨g, hu fun k => (Category.assoc _ _ _).trans ((congrArg (a.act k ≫ ·) (hg k)).trans
      ((congrFun a.fac k).trans (hf k).symm)), funext hg⟩
  exact ⟨t, ⟨IsTerminal.ofUniqueHom (fun a => (hom a).some) fun a g => Subtype.ext
    (hu fun k => (congrFun g.2.2 k).trans (congrFun (hom a).some.2.2 k).symm)⟩⟩

/-- The cone of an algebra at `ξ` factors through the fibre over the corolla. -/
theorem exists_factorsThrough_nerveCocone {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {I : Fin n → SimplexCategory} {M : NDelta.over.{u} I ⟶ C} (hp : IsCoCartesianFibration p)
    (hM : M ≫ p = NDelta.overProj I) (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) :
    ∃ h x, FactorsThrough p (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M) h ∧
      ι₁ ≫ h = SSet.const x := by
  obtain ⟨F, hF⟩ := exists_isConeAt hM ξ
  obtain ⟨ε, hε⟩ := hF.exists_iso
  obtain ⟨G, h, h₁, h₂, h₀, hx⟩ := exists_activeFactorisation hp
    (x := ⟨_, hF.app_coneVertex_mem hM⟩) (g := pushout.inl _ _ ≫ F ≫ (activePart p).ι) (by
      rw [reassoc_of% ι₁_inl, SSet.const_comp]
      rfl) fun k => isActiveEdge_app (pushout.inl _ _ ≫ F) _
  have H := FactorsThrough.whiskerRight ε.inv ⟨G, h₁, h₂, h₀⟩
  rw [hε, ← comp_whiskerRight_assoc, ε.inv_hom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp] at H
  exact ⟨_, _, H, (ι₁_comp_assoc _ _).trans ((congrArg _ hx).trans (SSet.comp_const _ _))⟩

end ComparisonTheorems.CompositeAlgebra
