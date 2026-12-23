import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.BaseChangeInvariance

/-!
# A criterion for ambidexterity

Let `q` be a Beck–Chevalley fibration over a quasicategory with base-change data, and let `f` be a
`0`-truncated edge of the base, in the sense that the diagonal of its diagonal is an equivalence.
Then `ν_f` is a retraction of the unit of `f_! ⊣ f^*`. So `f` is `0`-ambidextrous as soon as every
retraction of the unit is the counit of an adjunction `f^* ⊣ f_!`, for `f`, its diagonal and all
their pullbacks.

## Main definitions

* `ComplementaryLemmas.IsCounitOfRetraction`: every retraction of the unit is the counit of an adjunction.

## Main results

* `ComplementaryLemmas.isNAmbidextrous_zero`: the criterion.
-/

universe u

open CategoryTheory Bicategory Simplicial SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatCriterion (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] (D : BaseChangeData q)

/-- Every retraction of the unit of `f_! ⊣ f^*` is the counit of an adjunction `f^* ⊣ f_!`. -/
def IsCounitOfRetraction {x y : X _⦋0⦌} (f : SSet.Edge x y) : Prop :=
  ∀ ν : (D.adj f).push ≫ (D.adj f).pull ⟶ 𝟙 _, (D.adj f).adj.unit ≫ ν = 𝟙 _ →
    ∃ A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push, A.counit = ν

variable [Quasicategory X] {x' y' x y : X _⦋0⦌} {f' : SSet.Edge x' y'} {f : SSet.Edge x y}
  {u : SSet.Edge x' x} {v : SSet.Edge y' y}

/-- Pullbacks of monomorphisms are monomorphisms. -/
theorem nonempty_invStruct_diag_of_isPullbackSquare (S : EdgeSquare f' f u v)
    (hS : IsPullbackSquare S.lower S.upper) (hf : Nonempty (D.kernelPair f).diag.InvStruct) :
    Nonempty (D.kernelPair f').diag.InvStruct := by
  obtain ⟨w, P₁, P₂, H, Δ, I₁, I₂, -, -, -, -, -, -, hpb⟩ :=
    exists_kernelPairMap S (D.kernelPair f') (D.kernelPair f)
  exact nonempty_invStruct_of_isPullbackSquare (hpb hS).2 hf

/-- If the diagonal of `f` has a unit at a stage, then `ν_f` is the counit of an adjunction, if
every retraction of the unit is one. -/
theorem hasCounit_of_isCounitOfRetraction {k : ℕ}
    (hf : Nonempty (D.kernelPair (D.kernelPair f).diag).diag.InvStruct)
    (hm : (D.unitAux k (D.kernelPair f).diag).isSome) (h : IsCounitOfRetraction D f) :
    D.HasCounit (D.unitAux k) f := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hm
  exact ⟨m, hm, h _ (unit_comp_counitOfDiag D f m (counit_comp_unitAux D k _ hf hm))⟩

/-- A monomorphism has a unit at stage `1`, if for all its pullbacks the retractions of the unit are
counits. -/
theorem isSome_unitAux_one (hf : Nonempty (D.kernelPair f).diag.InvStruct)
    (h : ∀ ⦃x' y' : X _⦋0⦌⦄ ⦃f' : SSet.Edge x' y'⦄ ⦃u : SSet.Edge x' x⦄ ⦃v : SSet.Edge y' y⦄
      (S : EdgeSquare f' f u v), IsPullbackSquare S.lower S.upper → IsCounitOfRetraction D f') :
    (D.unitAux 1 f).isSome := by
  have key : ∀ ⦃x' y' : X _⦋0⦌⦄ ⦃f' : SSet.Edge x' y'⦄ ⦃u : SSet.Edge x' x⦄ ⦃v : SSet.Edge y' y⦄
      (S : EdgeSquare f' f u v), IsPullbackSquare S.lower S.upper →
      D.HasCounit (D.unitAux 0) f' := by
    intro x' y' f' u v S hS
    have hf' := nonempty_invStruct_diag_of_isPullbackSquare D S hS hf
    have e : D.unitAux 0 (D.kernelPair f').diag = some _ := dif_pos hf'
    exact hasCounit_of_isCounitOfRetraction D (nonempty_invStruct_diagonal
      (D.kernelPair _).isPullback (D.kernelPair _).diag₁ hf')
      (Option.isSome_iff_exists.2 ⟨_, e⟩) (h S hS)
  have hs : D.IsAmbiStep (D.unitAux 0) f := ⟨key _ (EdgeSquare.isPullbackSquare_const f),
    fun _ _ _ _ _ _ τ₁ τ₂ hσ => key ⟨_, τ₁, τ₂⟩ hσ⟩
  have e : D.unitAux 1 f = some _ := dif_pos hs
  exact Option.isSome_iff_exists.2 ⟨_, e⟩

variable {D : BaseChange q}

/-- **A criterion for ambidexterity.** A `0`-truncated edge `f` is `0`-ambidextrous if every
retraction of the unit is a counit, for all pullbacks of `f` and of its diagonal. -/
theorem isNAmbidextrous_zero (hf : Nonempty (D.kernelPair (D.kernelPair f).diag).diag.InvStruct)
    (h : ∀ ⦃x' y' : X _⦋0⦌⦄ ⦃f' : SSet.Edge x' y'⦄ ⦃u : SSet.Edge x' x⦄ ⦃v : SSet.Edge y' y⦄
      (S : EdgeSquare f' f u v), IsPullbackSquare S.lower S.upper →
      IsCounitOfRetraction D.toBaseChangeData f')
    (h' : ∀ ⦃x' y' : X _⦋0⦌⦄ ⦃f' : SSet.Edge x' y'⦄ ⦃u : SSet.Edge x' x⦄
      ⦃v : SSet.Edge y' (D.kernelPair f).pt⦄ (S : EdgeSquare f' (D.kernelPair f).diag u v),
      IsPullbackSquare S.lower S.upper → IsCounitOfRetraction D.toBaseChangeData f') :
    D.IsNAmbidextrous 0 f := by
  have key : ∀ ⦃x' y' : X _⦋0⦌⦄ ⦃f' : SSet.Edge x' y'⦄ ⦃u : SSet.Edge x' x⦄ ⦃v : SSet.Edge y' y⦄
      (S : EdgeSquare f' f u v), IsPullbackSquare S.lower S.upper →
      D.HasCounit (D.unitAux 1) f' := by
    intro x' y' f' u v S hS
    obtain ⟨w, P₁, P₂, H, Δ, I₁, I₂, -, -, -, -, -, -, hpb⟩ :=
      exists_kernelPairMap S (D.kernelPair f') (D.kernelPair f)
    have hΔ := (hpb hS).2
    have hf' := nonempty_invStruct_diag_of_isPullbackSquare D.toBaseChangeData Δ hΔ hf
    refine hasCounit_of_isCounitOfRetraction _ hf'
      (isSome_unitAux_one _ hf' fun x'' y'' g u' v' R hR => ?_) (h S hS)
    obtain ⟨_, _, R', hR'⟩ := EdgeSquare.exists_comp hR hΔ
    exact h' R' hR'
  have hs : D.IsAmbiStep (D.unitAux 1) f := ⟨key _ (EdgeSquare.isPullbackSquare_const f),
    fun _ _ _ _ _ _ τ₁ τ₂ hσ => key ⟨_, τ₁, τ₂⟩ hσ⟩
  have e : D.unitAux 2 f = some _ := dif_pos hs
  exact ⟨by decide, Option.isSome_iff_exists.2 ⟨_, e⟩⟩

end ComplementaryLemmas
