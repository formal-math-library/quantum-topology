/-
Final pointed actions on fine arrows from those on the fine arrows that use one member.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.ZeroSlices
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.MemberActions

/-!
# Final pointed actions member by member

Suppose families of pointed actions on the fine arrows that use one of two disjoint sets of
members extend to those that use both.  As all pointed actions on the fine arrows that use no
member are final, those on the fine arrows that use a set of members are final when their
restrictions to the single members are, and there are final ones when there are on each member
(compare Lurie, *Higher algebra*, Lemma 3.1.3.4).

## Main results

* `FieldTheoryResults.DefectTriple.SliceActions.isStronglyFinal_iff_members`.
* `FieldTheoryResults.DefectTriple.SliceActions.exists_isStronglyFinal_members`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple.SliceActions

open Squares (classSections cells)
open ArrowLabels (fineUsing)

variable {d : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}} {B : (cubeFamilies.{1} d : SSet.{1}) ⟶ V}

/-- The fine arrows that use only one of two sets. -/
abbrev eitherPart (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) (S₁ S₂ : Set ℕ) :
    (cells (𝟙 (Targets d)) σ).Subcomplex :=
  fineUsing (singleCubesProj d) σ S₁ ⊔ fineUsing (singleCubesProj d) σ S₂

/-- A pointed action on each of two parts. -/
abbrev IsPointedOnEither (q : V ⟶ NFin.{1}) (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) (S₁ S₂ : Set ℕ)
    (g : nerve SmallFamily.{1} ⊗ (eitherPart σ S₁ S₂ : SSet.{1}) ⟶ V) : Prop :=
  IsPointedAction q (inertOver (cubeFamilies.proj.{1} d)
      (fineMap σ S₁ ≫ (FactorizationHomology.singleCubes.{1} d).ι)) Set.univ
    (nerve SmallFamily.{1} ◁ Subcomplex.homOfLE le_sup_left ≫ g) ∧
  IsPointedAction q (inertOver (cubeFamilies.proj.{1} d)
      (fineMap σ S₂ ≫ (FactorizationHomology.singleCubes.{1} d).ι)) Set.univ
    (nerve SmallFamily.{1} ◁ Subcomplex.homOfLE le_sup_right ≫ g)

/-- Either part lies in the part of both sets. -/
theorem eitherPart_le (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) (S₁ S₂ : Set ℕ) :
    eitherPart σ S₁ S₂ ≤ fineUsing (singleCubesProj d) σ (S₁ ∪ S₂) :=
  sup_le (fun _ _ hx i => ⟨(hx i).1, (hx i).2.mono Set.subset_union_left⟩)
    fun _ _ hx i => ⟨(hx i).1, (hx i).2.mono Set.subset_union_right⟩

/-- The fine arrows that use only members in two sets use only common members. -/
theorem fineUsing_inf (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) (S₁ S₂ : Set ℕ) :
    fineUsing (singleCubesProj d) σ S₁ ⊓ fineUsing (singleCubesProj d) σ S₂ =
      fineUsing (singleCubesProj d) σ (S₁ ∩ S₂) := by
  refine le_antisymm (fun _ _ hx i => ⟨(hx.1 i).1, fun j hj => ?_⟩)
    (le_inf (fun _ _ hx i => ⟨(hx i).1, (hx i).2.mono Set.inter_subset_left⟩)
      fun _ _ hx i => ⟨(hx i).1, (hx i).2.mono Set.inter_subset_right⟩)
  by_cases h : (j : ℕ) ∈ S₁
  · exact (hx.2 i).2 j fun h' => hj ⟨h, h'⟩
  · exact (hx.1 i).2 j h

/-- Families of pointed actions on the fine arrows that use one of two disjoint sets of members
extend to those that use both. -/
def MembersExtend (q : V ⟶ NFin.{1}) (B : (cubeFamilies.{1} d : SSet.{1}) ⟶ V) : Prop :=
  ∀ (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) (S₁ S₂ : Set ℕ), Disjoint S₁ S₂ →
    HasExtensions q
      (nerve SmallFamily.{1} ◁ fineMap σ (S₁ ∪ S₂) ≫
        nerve SmallFamily.{1} ◁ (FactorizationHomology.singleCubes.{1} d).ι ≫
          smashProj smallEnvelope (cubeFamilies.proj.{1} d))
      (nerve SmallFamily.{1} ◁ Subcomplex.homOfLE (eitherPart_le σ S₁ S₂))
      (IsPointedAction q (inertOver (cubeFamilies.proj.{1} d)
        (fineMap σ (S₁ ∪ S₂) ≫ (FactorizationHomology.singleCubes.{1} d).ι)) Set.univ)
      (IsPointedOnEither q σ S₁ S₂)
      (lift (SSet.const (nerveEquiv.symm smallModule.{1})) (𝟙 _))
      (lift (SSet.const (nerveEquiv.symm smallModule.{1})) (𝟙 _))
      (Subcomplex.homOfLE (eitherPart_le σ S₁ S₂))
      (fineMap σ (S₁ ∪ S₂) ≫ (FactorizationHomology.singleCubes.{1} d).ι ≫ B)

/-- Restricting to fewer members twice. -/
theorem toFewer_toFewer (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) {S S' S'' : Set ℕ} (h : S ⊆ S')
    (h' : S' ⊆ S'') (w : (actionsOn q B (fineMap σ S'') : SSet.{1}) _⦋0⦌) :
    (toFewer σ h).app _ ((toFewer σ h').app _ w) = (toFewer σ (h.trans h')).app _ w :=
  pull_pull _ _ _ _ w

/-- Restriction between equal parts keeps and detects finals, and restricts onto all. -/
theorem toFewer_of_eq (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) {S S' : Set ℕ} (h : S ⊆ S')
    (he : fineUsing (singleCubesProj d) σ S = fineUsing (singleCubesProj d) σ S') :
    (∀ w : (actionsOn q B (fineMap σ S') : SSet.{1}) _⦋0⦌,
      IsStronglyFinal ((toFewer σ h).app _ w) ↔ IsStronglyFinal w) ∧
    ((∃ w : (actionsOn q B (fineMap σ S) : SSet.{1}) _⦋0⦌, IsStronglyFinal w) →
      ∃ w : (actionsOn q B (fineMap σ S') : SSet.{1}) _⦋0⦌, IsStronglyFinal w) := by
  have key : ∀ (L L' : (cells (𝟙 (Targets d)) σ).Subcomplex) (hle : L ≤ L'), L = L' →
      (∀ w : (actionsOn q B (L'.ι ≫ altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌,
        IsStronglyFinal ((pull (Subcomplex.homOfLE hle) rfl :
          (actionsOn q B (L'.ι ≫ altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) ⟶
            (actionsOn q B (L.ι ≫ altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1})).app _ w) ↔
          IsStronglyFinal w) ∧
      ((∃ w : (actionsOn q B (L.ι ≫ altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌,
        IsStronglyFinal w) →
        ∃ w : (actionsOn q B (L'.ι ≫ altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌,
          IsStronglyFinal w) := by
    rintro L _ hle rfl
    refine ⟨fun w => Iff.of_eq (congrArg IsStronglyFinal (relativeSections_ext ?_)), id⟩
    exact (lift_pull (Subcomplex.homOfLE hle) rfl w).trans
      ((congrArg (fun a => nerve SmallFamily.{1} ◁ a ≫ _) (Subcomplex.homOfLE_refl _)).trans
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)))
  exact key _ _ _ he

variable (hq : InfinityCat.IsSymmetricMonoidal q)
  (hB : IsSymMonFunctor (cubeFamilies.proj.{1} d) q B) (hext : MembersExtend q B)

include hq hB hext

/-- **Two disjoint sets of members.** -/
theorem isStronglyFinal_union (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) {S₁ S₂ : Set ℕ}
    (hS : Disjoint S₁ S₂) :
    (∀ w : (actionsOn q B (fineMap σ (S₁ ∪ S₂)) : SSet.{1}) _⦋0⦌,
      IsStronglyFinal ((toFewer σ Set.subset_union_left).app _ w) →
      IsStronglyFinal ((toFewer σ Set.subset_union_right).app _ w) → IsStronglyFinal w) ∧
    ((∃ w : (actionsOn q B (fineMap σ S₁) : SSet.{1}) _⦋0⦌, IsStronglyFinal w) →
      (∃ w : (actionsOn q B (fineMap σ S₂) : SSet.{1}) _⦋0⦌, IsStronglyFinal w) →
      (∃ w : (actionsOn q B (fineMap σ (S₁ ∪ S₂)) : SSet.{1}) _⦋0⦌, IsStronglyFinal w) ∧
      ∀ w : (actionsOn q B (fineMap σ (S₁ ∪ S₂)) : SSet.{1}) _⦋0⦌, IsStronglyFinal w →
        IsStronglyFinal ((toFewer σ Set.subset_union_left).app _ w) ∧
          IsStronglyFinal ((toFewer σ Set.subset_union_right).app _ w)) := by
  have := hq.isCoCartesianFibration.1
  let π : (cells (𝟙 (Targets d)) σ : SSet.{1}) ⟶ Targets d := altSlice.forget (σ ≫ 𝟙 _)
  let A₁ := fineUsing (singleCubesProj d) σ S₁
  let A₂ := fineUsing (singleCubesProj d) σ S₂
  have h₁ : A₁ ≤ fineUsing (singleCubesProj d) σ (S₁ ∪ S₂) :=
    fun _ _ hx i => ⟨(hx i).1, (hx i).2.mono Set.subset_union_left⟩
  have h₂ : A₂ ≤ fineUsing (singleCubesProj d) σ (S₁ ∪ S₂) :=
    fun _ _ hx i => ⟨(hx i).1, (hx i).2.mono Set.subset_union_right⟩
  have hzero : ∀ v : (PartActions.actions (cubeFamilies.proj.{1} d) q
      (FactorizationHomology.singleCubes.{1} d).ι B π (A₁ ⊓ A₂) : SSet.{1}) _⦋0⦌,
        IsStronglyFinal v := by
    rw [fineUsing_inf σ S₁ S₂, Set.disjoint_iff_inter_eq_empty.1 hS]
    exact isStronglyFinal_fineMap_empty hq hB σ
  exact ⟨fun w a b => PartActions.isStronglyFinal_of_two (π := π) hB.1 h₁ h₂
      (hext σ S₁ S₂ hS) hzero w a b,
    fun a b => PartActions.exists_isStronglyFinal_two (π := π) hB.1 h₁ h₂
      (hext σ S₁ S₂ hS) hzero a b⟩

/-- **Finitely many members.** -/
theorem isStronglyFinal_finite (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) {S : Set ℕ} (hS : S.Finite) :
    (∀ w : (actionsOn q B (fineMap σ S) : SSet.{1}) _⦋0⦌,
      (∀ (i : ℕ) (hi : i ∈ S),
        IsStronglyFinal ((toFewer σ (Set.singleton_subset_iff.2 hi)).app _ w)) →
      IsStronglyFinal w) ∧
    ((∀ i ∈ S, ∃ w : (actionsOn q B (fineMap σ {i}) : SSet.{1}) _⦋0⦌, IsStronglyFinal w) →
      (∃ w : (actionsOn q B (fineMap σ S) : SSet.{1}) _⦋0⦌, IsStronglyFinal w) ∧
      ∀ w : (actionsOn q B (fineMap σ S) : SSet.{1}) _⦋0⦌, IsStronglyFinal w →
        ∀ (i : ℕ) (hi : i ∈ S),
          IsStronglyFinal ((toFewer σ (Set.singleton_subset_iff.2 hi)).app _ w)) := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun w _ => isStronglyFinal_fineMap_empty hq hB σ w,
      fun _ => ⟨exists_isStronglyFinal_fineMap_empty hq hB σ, fun _ _ _ hi => hi.elim⟩⟩
  | @insert a S ha _ ih =>
    rw [Set.insert_eq]
    obtain ⟨hup, hdown⟩ := isStronglyFinal_union hq hB hext σ (S₁ := {a}) (S₂ := S)
      (Set.disjoint_singleton_left.2 ha)
    refine ⟨fun w h => hup w ?_ (ih.1 _ fun i hi => ?_), fun h => ?_⟩
    · exact h a (Or.inl rfl)
    · rw [toFewer_toFewer]
      exact h i (Or.inr hi)
    · obtain ⟨hex, hparts⟩ := ih.2 fun i hi => h i (Or.inr hi)
      obtain ⟨hex', hparts'⟩ := hdown (h a (Or.inl rfl)) hex
      refine ⟨hex', fun w hw i hi => ?_⟩
      obtain rfl | hi := hi
      · exact (hparts' w hw).1
      · exact (congrArg IsStronglyFinal (toFewer_toFewer σ (Set.singleton_subset_iff.2 hi)
          Set.subset_union_right w)).mp (hparts _ (hparts' w hw).2 i hi)

omit hq hB hext in
/-- Only the members of the family count. -/
theorem fineUsing_inter_Iio (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) (S : Set ℕ) :
    fineUsing (singleCubesProj d) σ (S ∩ Set.Iio (FinPtd.card (nerveEquiv
        ((singleCubesProj d).app _ (σ.app _ (stdSimplex.obj₀Equiv.symm 0)))))) =
      fineUsing (singleCubesProj d) σ S := by
  refine congrArg (SSet.fullSubcomplex_o _) (funext fun c => propext (and_congr_right fun _ =>
    ⟨fun h => h.mono Set.inter_subset_left, fun h j hj => h j fun hjS => hj ⟨hjS, ?_⟩⟩))
  exact j.isLt.trans_eq (congrArg FinPtd.card (chain_obj_zero σ c))

/-- **Final pointed actions on fine arrows are final at each member used**, when there are final
ones at each. -/
theorem isStronglyFinal_iff_members (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) (S : Set ℕ)
    (h : ∀ i ∈ S, ∃ w : (actionsOn q B (fineMap σ {i}) : SSet.{1}) _⦋0⦌, IsStronglyFinal w)
    (w : (actionsOn q B (fineMap σ S) : SSet.{1}) _⦋0⦌) :
    IsStronglyFinal w ↔ ∀ (i : ℕ) (hi : i ∈ S),
      IsStronglyFinal ((toFewer σ (Set.singleton_subset_iff.2 hi)).app _ w) := by
  let n := FinPtd.card (nerveEquiv
    ((singleCubesProj d).app _ (σ.app _ (stdSimplex.obj₀Equiv.symm 0))))
  have hsub : S ∩ Set.Iio n ⊆ S := Set.inter_subset_left
  obtain ⟨hback, -⟩ := toFewer_of_eq σ hsub (fineUsing_inter_Iio σ S)
  obtain ⟨hup, hdown⟩ := isStronglyFinal_finite hq hB hext σ (S := S ∩ Set.Iio n)
    ((Set.finite_Iio n).inter_of_right S)
  refine ⟨fun hw i hi => ?_, fun hw => (hback w).1 (hup _ fun i hi => ?_)⟩
  · by_cases hin : i < n
    · have := (hdown fun j hj => h j hj.1).2 _ ((hback w).2 hw) i ⟨hi, hin⟩
      rwa [toFewer_toFewer] at this
    · have he : fineUsing (singleCubesProj d) σ ∅ = fineUsing (singleCubesProj d) σ {i} := by
        refine Eq.trans ?_ (fineUsing_inter_Iio σ {i})
        exact congrArg _ (Set.singleton_inter_eq_empty.2 (show i ∉ Set.Iio n from hin)).symm
      exact ((toFewer_of_eq σ (Set.empty_subset _) he).1 _).1
        (isStronglyFinal_fineMap_empty hq hB σ _)
  · rw [toFewer_toFewer]
    exact hw i hi.1

/-- **There are final pointed actions on fine arrows when there are at each member.** -/
theorem exists_isStronglyFinal_members (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) (S : Set ℕ)
    (h : ∀ i ∈ S, ∃ w : (actionsOn q B (fineMap σ {i}) : SSet.{1}) _⦋0⦌, IsStronglyFinal w) :
    ∃ w : (actionsOn q B (fineMap σ S) : SSet.{1}) _⦋0⦌, IsStronglyFinal w :=
  (toFewer_of_eq σ Set.inter_subset_left (fineUsing_inter_Iio σ S)).2
    ((isStronglyFinal_finite hq hB hext σ ((Set.finite_Iio _).inter_of_right S)).2
      fun i hi => h i hi.1).1

end FieldTheoryResults.DefectTriple.SliceActions

end
