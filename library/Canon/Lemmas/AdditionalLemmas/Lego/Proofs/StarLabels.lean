/-
Labels of the steps between standard markings with given curves.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.StepImages

/-!
# Labels in a star

The standard markings which contain the curves of a cut, with given points on them, are joined by
steps inside the pieces of the cut.  If these pieces are places of moves, then the labels of all
these steps are the differences of a function, since steps in different pieces commute.

## Main results

* `AdditionalLemmas.Lego.exists_chain_inStar`: steps inside the pieces.
* `AdditionalLemmas.Lego.IsFlat.exists_starLabel`: the function.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {g n : ℕ} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ} {M₀ M N : StandardMarking X}
  {U : Set S} {D : Set (Set S)}

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- **Steps inside the pieces of a cut** join all standard markings of its star. -/
theorem exists_chain_inStar (hS : IsOfType S g n 0) (hC : IsCut M₀.1 U D)
    (hM : InStar M₀.1 U D M.1) (hN : InStar M₀.1 U D N.1) :
    Relation.ReflTransGen (fun A B : StandardMarking X => InStar M₀.1 U D A.1 ∧
      InStar M₀.1 U D B.1 ∧ ∃ W ∈ piecesIn I U D, Marking.AgreeOutside W A.1 B.1) M N := by
  suffices key : ∀ ℛ : Set (Set S), ℛ.Finite → ∀ M : StandardMarking X, InStar M₀.1 U D M.1 →
      (∀ W ∈ piecesIn I U D, W ∉ ℛ → InsideEq W M.1 N.1) → Relation.ReflTransGen
        (fun A B : StandardMarking X => InStar M₀.1 U D A.1 ∧ InStar M₀.1 U D B.1 ∧
          ∃ W ∈ piecesIn I U D, Marking.AgreeOutside W A.1 B.1) M N from
    key _ (finite_piecesIn hS hC) M hM fun W hW hW' => absurd hW hW'
  intro ℛ hf
  induction ℛ, hf using Set.Finite.induction_on with
  | empty =>
    intro M hM h
    obtain rfl : M = N := Subtype.ext (hC.eq_of_insideEq hM hN fun W hW => h W hW (notMem_empty W))
    exact .refl
  | @insert W ℛ _ _ ih =>
    intro M hM h
    by_cases hW : W ∈ piecesIn I U D
    · have hc := IsCut.compatible hM hN hW
      have h1 := agreeOutside_splice hc
      have hM' := IsCut.inStar_of_agreeOutside hM hW Subset.rfl h1
      refine .head ⟨hM, hM', W, hW, h1⟩
        (ih ⟨splice hc, isStandard_splice hc M.2 N.2⟩ hM' fun V hV hVℛ => ?_)
      rcases IsCut.piece_eq_or_disjoint hV hW with rfl | hd
      · exact splice_inside hc
      · refine (insideEq_of_agreeOutside h1 (IsCut.isAdapted_piece hM hV)
          (IsCut.isAdapted_piece hM' hV) hd).symm.trans (h V hV ?_)
        rintro (rfl | hV')
        · obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hV.1).nonempty
          exact disjoint_left.1 hd hy hy
        · exact hVℛ hV'
    · exact ih M hM fun V hV hVℛ => h V hV (by rintro (rfl | hV'); exacts [hW hV, hVℛ hV'])

/-- **Labels in a star.**  The labels of the steps inside the pieces of a cut are the differences of
a function, if the pieces are places of moves. -/
theorem IsFlat.exists_starLabel (hθ : IsFlat θ) (h4 : IsSimplyConnectedType 0 4)
    (hS : IsOfType S g n 0) (hC : IsCut M₀.1 U D)
    (hm : ∀ W ∈ piecesIn I U D, Marking.IsMovePiece W) :
    ∃ F : StandardMarking X → Γ, ∀ W ∈ piecesIn I U D, ∀ M N : StandardMarking X,
      InStar M₀.1 U D M.1 → Marking.AgreeOutside W M.1 N.1 → F N = F M * stepLabel θ M N := by
  classical
  suffices key : ∀ ℛ : Set (Set S), ℛ.Finite → ℛ ⊆ piecesIn I U D →
      ∃ F : StandardMarking X → Γ, ∀ W ∈ ℛ, ∀ M N : StandardMarking X,
        InStar M₀.1 U D M.1 → Marking.AgreeOutside W M.1 N.1 → F N = F M * stepLabel θ M N from
    key _ (finite_piecesIn hS hC) Subset.rfl
  intro ℛ hf
  induction ℛ, hf using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨1, fun W hW => absurd hW (notMem_empty W)⟩
  | @insert W ℛ hW' _ ih =>
    intro hsub
    obtain ⟨F, hF⟩ := ih ((subset_insert W ℛ).trans hsub)
    have hW := hsub (mem_insert W ℛ)
    have hc : ∀ {A : StandardMarking X}, InStar M₀.1 U D A.1 → Compatible D W A.1 M₀.1 := fun hA =>
      IsCut.compatible hA hC.inStar_self hW
    -- the marking which is the given one inside `W`
    let ρ : StandardMarking X → StandardMarking X := fun A =>
      if hA : InStar M₀.1 U D A.1 then ⟨splice (hc hA), isStandard_splice (hc hA) A.2 M₀.2⟩ else A
    have hρ : ∀ {A} (hA : InStar M₀.1 U D A.1), (ρ A).1 = splice (hc hA) := fun hA => by
      simp only [ρ, dif_pos hA]
    have hρW : ∀ {A}, InStar M₀.1 U D A.1 → Marking.AgreeOutside W A.1 (ρ A).1 := fun hA => by
      rw [hρ hA]
      exact agreeOutside_splice (hc hA)
    refine ⟨fun A => F (ρ A) * stepLabel θ (ρ A) A, ?_⟩
    rintro V (rfl | hV) M N hM hMN <;> beta_reduce
    · have hN := IsCut.inStar_of_agreeOutside hM hW Subset.rfl hMN
      have he : ρ M = ρ N := by
        refine Subtype.ext ?_
        rw [hρ hM]
        obtain ⟨h1, h2, h3⟩ := splice_inside (hc hN)
        exact splice_eq_of_agreeOutside (hc hM) (agreeOutside_trans hMN (hρW hN))
          (by rw [hρ hN, h1]) (by rw [hρ hN, h2]) (by rw [hρ hN, h3])
      rw [he, mul_assoc, hθ.stepLabel_mul h4 hS (hm _ hW) (he ▸ agreeOutside_symm (hρW hM)) hMN]
    · have hVp := hsub (mem_insert_of_mem W hV)
      have hN := IsCut.inStar_of_agreeOutside hM hVp Subset.rfl hMN
      have hd : Disjoint W V := by
        refine (IsCut.piece_eq_or_disjoint hVp hW).resolve_left ?_
        rintro rfl
        exact hW' hV
      have hρM := IsCut.inStar_of_agreeOutside hM hW Subset.rfl (hρW hM)
      have hρMN : Marking.AgreeOutside V (ρ M).1 (ρ N).1 := by
        rw [hρ hM, hρ hN]
        exact agreeOutside_splice_splice hd (hc hM) (hc hN) hMN
      rw [hF V hV _ _ hρM hρMN, mul_assoc, mul_assoc, hθ.stepLabel_square h4 hS (hm _ hVp) (hm _ hW)
        hd.symm hρMN hMN (agreeOutside_symm (hρW hM)) (agreeOutside_symm (hρW hN))]

end AdditionalLemmas.Lego
