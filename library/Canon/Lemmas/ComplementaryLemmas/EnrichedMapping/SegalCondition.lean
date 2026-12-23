import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.UnitSection
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.Components
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses

/-!
# The Segal condition for corepresented functors

In a planar ∞-operad, a map from an object over `[0]` to an object over `[n]` is, up to homotopy, a
family of maps to the `n` components. A functor that is corepresented through a universal arrow
over `[0]` therefore turns an object over `[n]` into the product of the values at its components.

## Main results

* `ComplementaryLemmas.bijective_components`: maps out of an object over `[0]`.
* `ComplementaryLemmas.bijective_components_of_isUniversalArrow`: the same for a corepresented functor.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat FoundationalLemmas.InfinityOperad
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace ComplementaryLemmas

/-- Edges out of `[0]` with the same target are equal. -/
theorem eq_of_δ_one_eq_zero {s s' : deltaOpNerve.{u} _⦋1⦌}
    (h : deltaOpNerve.δ 1 s = deltaOpVertex 0) (h' : deltaOpNerve.δ 1 s' = deltaOpVertex 0)
    (h₀ : deltaOpNerve.δ 0 s = deltaOpNerve.δ 0 s') : s = s' := by
  obtain ⟨s⟩ := s
  obtain ⟨s'⟩ := s'
  refine congrArg ULift.up ?_
  have hs : s.left = op ⦋0⦌ := congrArg (fun x => x.down.left) h
  have hs' : s'.left = op ⦋0⦌ := congrArg (fun x => x.down.left) h'
  have hr : s.right = s'.right := congrArg (fun x => x.down.left) h₀
  refine ComposableArrows.ext₁ (hs.trans hs'.symm) hr ?_
  have hi : Limits.IsInitial s.left := by
    rw [hs]
    exact Limits.initialOpOfTerminal SimplexCategory.isTerminalZero
  exact hi.hom_ext _ _

/-- A triangle in `Δᵒᵖ` is determined by its two short sides. -/
theorem eq_of_δ_two_of_δ_zero {s s' : deltaOpNerve.{u} _⦋2⦌}
    (h₂ : deltaOpNerve.δ 2 s = deltaOpNerve.δ 2 s')
    (h₀ : deltaOpNerve.δ 0 s = deltaOpNerve.δ 0 s') : s = s' := by
  obtain ⟨s⟩ := s
  obtain ⟨s'⟩ := s'
  refine congrArg ULift.up ((Nerve.strictSegal SimplexCategoryᵒᵖ).spineInjective (n := 2)
    (SSet.Path.ext' fun i => ?_))
  have h (φ : ⦋1⦌ ⟶ ⦋2⦌) (hφ : SimplexCategory.mkOfSucc i = φ)
      (hs : (nerve SimplexCategoryᵒᵖ).map φ.op s = (nerve SimplexCategoryᵒᵖ).map φ.op s') :
      (nerve SimplexCategoryᵒᵖ).map (SimplexCategory.mkOfSucc i).op s =
        (nerve SimplexCategoryᵒᵖ).map (SimplexCategory.mkOfSucc i).op s' := by rwa [hφ]
  revert i
  refine Fin.forall_fin_two.2 ⟨fun h => ?_, fun h => ?_⟩
  · exact h (SimplexCategory.δ 2) (by decide) (congrArg ULift.down h₂)
  · exact h (SimplexCategory.δ 0) (by decide) (congrArg ULift.down h₀)

variable {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}

/-- **Maps out of an object over `[0]`** into an object `x` over `[n]` are, up to homotopy, the
families of maps to the `n` components of `x`. -/
theorem bijective_components [Quasicategory V] (hq : IsPlanarInfinityOperad q) {z x : V _⦋0⦌}
    (hz : q.app _ z = deltaOpVertex 0) {n : ℕ} (hx : q.app _ x = deltaOpVertex n)
    {y : Fin n → V _⦋0⦌} (e : ∀ i, Edge x (y i))
    (he : ∀ i, q.app _ (e i).edge = deltaOpRho n i ∧ IsCocartesianEdge q (e i).edge) :
    Function.Bijective fun (g : HomotopyCategory.mk (V := (truncation 2).obj V) z ⟶
      HomotopyCategory.mk x) (i : Fin n) => g ≫ HomotopyCategory.homMk (e i).toTruncated := by
  have hP : IsRelativeProduct q x fun i => (e i).edge :=
    hq.2.2.1 n x _ hx fun i => ⟨(e i).src_eq, he i⟩
  have hb {w : V _⦋0⦌} (a : Edge z w) : deltaOpNerve.δ 1 (q.app _ a.edge) = deltaOpVertex 0 := by
    rw [← δ_naturality_apply q, a.src_eq, hz]
  have hu {w : V _⦋0⦌} (a a' : Edge z w) : q.app _ a.edge = q.app _ a'.edge :=
    eq_of_δ_one_eq_zero (hb a) (hb a') (by
      rw [← δ_naturality_apply q, ← δ_naturality_apply q, a.tgt_eq, a'.tgt_eq])
  refine ⟨fun g g' h => ?_, fun f => ?_⟩
  · obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨a', rfl⟩ := TwoCells.exists_homMk_eq g'
    choose f hf using fun i => TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk (e i).toTruncated)
    have t i := ((TwoCells.nonempty_compStruct_iff a (e i) (f i)).2 (hf i).symm).some
    have t' i := ((TwoCells.nonempty_compStruct_iff a' (e i) (f i)).2
      ((congrFun h i).symm.trans (hf i).symm)).some
    obtain ⟨W, hW₂, hW₀, hW₁, -⟩ := exists_homotopy_of_components hP (fun i => (e i).src_eq)
      a.edge a'.edge a.tgt_eq a'.tgt_eq (a.src_eq.trans a'.src_eq.symm) (hu a a')
      (fun i => (t i).simplex) (fun i => (t' i).simplex) (fun i => (t i).d₂) (fun i => (t i).d₀)
      (fun i => (t' i).d₂) (fun i => (t' i).d₀) (fun i => (t i).d₁.trans (t' i).d₁.symm)
      fun i => eq_of_δ_two_of_δ_zero
        (by rw [← δ_naturality_apply q, ← δ_naturality_apply q, (t i).d₂, (t' i).d₂, hu a a'])
        (by rw [← δ_naturality_apply q, ← δ_naturality_apply q, (t i).d₀, (t' i).d₀])
    have hW := (TwoCells.nonempty_compStruct_iff a (Edge.id x) a').1 ⟨⟨W, hW₂, hW₀, hW₁⟩⟩
    exact ((congrArg (HomotopyCategory.homMk a.toTruncated ≫ ·)
      (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm.trans hW
  · choose b hb' using fun i => TwoCells.exists_homMk_eq (f i)
    have h₀ : IsStronglyInitial (q.app _ z) := hz ▸ isStronglyInitial_deltaOpVertex_zero
    obtain ⟨β⟩ := h₀.nonempty_edge (q.app _ x)
    have hτ i : Nonempty (β.CompStruct ((e i).map q) ((b i).map q)) := by
      obtain ⟨σ, hσ₀, hσ⟩ := exists_boundary_two β ((e i).map q) ((b i).map q)
      exact hσ.1 (h₀ 1 σ hσ₀)
    have τ i := (hτ i).some
    obtain ⟨g, hg₁, hg₀, -, hT⟩ := exists_edge_of_components hP (fun i => (e i).src_eq) β.edge
      β.src_eq β.tgt_eq (fun i => (b i).edge) (fun i => (b i).src_eq)
      (fun i => (b i).tgt_eq.trans (e i).tgt_eq.symm) (fun i => (τ i).simplex)
      (fun i => (τ i).d₂) (fun i => (τ i).d₀) (fun i => (τ i).d₁)
    refine ⟨HomotopyCategory.homMk (Edge.mk g hg₁ hg₀).toTruncated, funext fun i => ?_⟩
    obtain ⟨T, hT₂, hT₀, hT₁, -⟩ := hT i
    exact ((TwoCells.nonempty_compStruct_iff (Edge.mk g hg₁ hg₀) (e i) (b i)).1
      ⟨⟨T, hT₂, hT₀, hT₁⟩⟩).trans (hb' i)

/-- **The Segal condition for a corepresented functor.** If `U` is corepresented by `c` through a
universal arrow over `[0]`, the maps from `c` to the value of `U` at an object `x` over `[n]` are,
up to homotopy, the families of maps to its values at the `n` components of `x`. -/
theorem bijective_components_of_isUniversalArrow [Quasicategory V] (hq : IsPlanarInfinityOperad q)
    {C : SSet.{u}} [Quasicategory C] {U : V ⟶ C} {z x : V _⦋0⦌}
    (hz : q.app _ z = deltaOpVertex 0) {c : C _⦋0⦌} {η : Edge c (U.app _ z)}
    (hη : IsUniversalArrow U η) {n : ℕ} (hx : q.app _ x = deltaOpVertex n)
    {y : Fin n → V _⦋0⦌} (e : ∀ i, Edge x (y i))
    (he : ∀ i, q.app _ (e i).edge = deltaOpRho n i ∧ IsCocartesianEdge q (e i).edge) :
    Function.Bijective fun (p : HomotopyCategory.mk (V := (truncation 2).obj C) c ⟶
      HomotopyCategory.mk (U.app _ x)) (i : Fin n) =>
        p ≫ HomotopyCategory.homMk ((e i).map U).toTruncated := by
  have h : Function.Bijective fun (f : ∀ i, HomotopyCategory.mk (V := (truncation 2).obj V) z ⟶
      HomotopyCategory.mk (y i)) (i : Fin n) => HomotopyCategory.homMk η.toTruncated ≫
        (mapHomotopyCategory ((truncation 2).map U)).map (f i) :=
    Function.Bijective.piMap fun i => hη.bijective_homMk (y i)
  refine (Function.Bijective.of_comp_iff _ (hη.bijective_homMk x)).1 ?_
  refine (congrArg Function.Bijective (funext fun g => funext fun i => ?_)).mp
    (h.comp (bijective_components hq hz hx e he))
  exact (congrArg (HomotopyCategory.homMk η.toTruncated ≫ ·)
    ((mapHomotopyCategory ((truncation 2).map U)).map_comp g
      (HomotopyCategory.homMk (e i).toTruncated))).trans (Category.assoc _ _ _).symm

end ComplementaryLemmas

end
