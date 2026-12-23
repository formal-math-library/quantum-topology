/-
A disc step of markings is a move inside the class; isotopic markings are joined by such moves.
-/
import Canon.Lemmas.BordismPresentation.Markings.IsotopyChain
import Canon.Lemmas.BordismPresentation.Markings.RelBase

/-!
# Isotopies as chains of moves

The place of a disc step is the piece, cut along the curves which miss the disc, that contains
the disc: at most one curve lies inside it, so it is a place of moves.  Hence two markings of one
class are joined by moves whose markings all have that class.

## Main results

* `BordismPresentation.Markings.IsDiscStep.exists_isMovePiece`: a disc step happens inside a place
  of moves.
* `BordismPresentation.Markings.IsDiscStep.isStep`: a disc step is a step inside the class.
* `BordismPresentation.Markings.exists_chain_isStep_of_toClass_eq`: isotopic markings.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {g n : ℕ} {M N : Marking X}

/-- A homeomorphism fixing the points off `U` leaves agreement with the image outside `U`. -/
theorem agreeOutside_of_fixed_compl {U : Set S} {D : Set (Set S)} {h : S ≃ₜ S}
    (hh : ∀ x, x ∉ U → h x = x) (hD : D ⊆ M.curves) (hU : IsCutComponent I D U)
    (hN : Marking.IsImage h M N) : Marking.AgreeOutside U M N := by
  have hhU : h '' U = U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_contra hy
      exact hy ((h.injective (hh _ hy)).symm ▸ hx)
    · intro hy
      refine ⟨h.symm y, by_contra fun hn => ?_, h.apply_symm_apply y⟩
      have := hh _ hn
      rw [h.apply_symm_apply] at this
      exact hn (this ▸ hy)
  have hfix : ∀ A : Set S, Disjoint A U → h '' A = A := fun A hA =>
    (image_congr fun x hx => hh x (disjoint_left.1 hA hx)).trans (image_id _)
  have hadM : M.IsAdapted U := ⟨D, hD, hU⟩
  have hDU : ∀ c ∈ D, Disjoint c U := fun c hc => disjoint_left.2 fun x hxc hxU =>
    (mem_region.1 (subset_region hU hxU)).2 c hc hxc
  have hsub : ∀ c : Set S, h '' c ⊆ U ↔ c ⊆ U := fun c => by
    conv_lhs => rw [← hhU]
    exact image_subset_image_iff h.injective
  have hmeet : ∀ A : Set S, (h '' A ∩ U).Nonempty ↔ (A ∩ U).Nonempty := fun A => by
    conv_lhs => rw [← hhU, ← image_inter h.injective, image_nonempty]
  refine ⟨hadM, ⟨D, fun c hc => ?_, hU⟩, ?_, ?_, ?_⟩
  · rw [hN.1]
    exact ⟨c, hD hc, hfix c (hDU c hc)⟩
  · rw [hN.1]
    ext c
    constructor
    · rintro ⟨hc, hcU⟩
      exact ⟨⟨c, hc, hfix c ((curve_subset_or_disjoint hadM hc).resolve_left hcU)⟩, hcU⟩
    · rintro ⟨⟨c, hc, rfl⟩, hcU⟩
      rw [hsub] at hcU
      simp only [hfix c ((curve_subset_or_disjoint hadM hc).resolve_left hcU)]
      exact ⟨hc, hcU⟩
  · rw [hN.2.1]
    ext p
    constructor
    · exact fun hp => ⟨⟨p, hp.1, hh p hp.2⟩, hp.2⟩
    · rintro ⟨⟨q, hq, rfl⟩, hpU⟩
      have : q ∉ U := fun hqU => hpU (hhU.subset (mem_image_of_mem h hqU))
      rw [hh q this]
      exact ⟨hq, this⟩
  · rw [hN.2.2]
    have key : ∀ {A : Set S}, ¬ (A ∩ U).Nonempty → h '' A = A := fun hA =>
      hfix _ (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hA))
    ext A
    constructor
    · rintro ⟨hA, hAU⟩
      have hne : ¬ (A ∩ U).Nonempty := fun hne => hAU ⟨hA, hne⟩
      exact ⟨⟨A, hA, key hne⟩, fun h' => hne h'.2⟩
    · rintro ⟨⟨A, hA, rfl⟩, hAU⟩
      have hne : ¬ (A ∩ U).Nonempty := fun hne => hAU ⟨⟨A, hA, rfl⟩, (hmeet A).2 hne⟩
      simp only [key hne]
      exact ⟨hA, fun h' => hne h'.2⟩

/-- A disc step is an isotopy inside a place of moves. -/
theorem IsDiscStep.exists_isMovePiece (hP : IsPieceCount X) (h : IsDiscStep M N) :
    ∃ U, Marking.IsMovePiece U ∧ Marking.AgreeOutside U M N ∧ ∃ f : S ≃ₜ S,
      Homeomorph.IsotopicThrough (Homeomorph.fixing Uᶜ) f 1 ∧
      Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) f 1 ∧
      Marking.IsImage f M N := by
  obtain ⟨D, hDc, hDconn, hone, f, hf, hN⟩ := h
  set D' : Set (Set S) := {c ∈ M.curves | ¬ (c ∩ D).Nonempty} with hD'
  have hsub : D' ⊆ M.curves := fun c hc => hc.1
  have hDreg : D \ I.boundary S ⊆ region I D' := fun x hx =>
    mem_region.2 ⟨hx.2, fun c hc hxc => hc.2 ⟨x, hxc, hx.1⟩⟩
  obtain ⟨x, hx⟩ := hDconn.nonempty
  set U := connectedComponentIn (region I D') x with hUdef
  have hU : IsCutComponent I D' U := ⟨x, hDreg hx, rfl⟩
  have hDU : D \ I.boundary S ⊆ U :=
    subset_of_isPreconnected hU hDconn.isPreconnected hDreg
      ⟨x, hx, mem_connectedComponentIn (hDreg hx)⟩
  have hsup : Uᶜ ⊆ Dᶜ ∪ I.boundary S := fun y hy => by
    by_cases hyD : y ∈ D
    · exact Or.inr (by_contra fun hyb => hy (hDU ⟨hyD, hyb⟩))
    · exact Or.inl hyD
  have hag := agreeOutside_of_fixed_compl (fun y hy => hf.mem_left y (hsup hy)) hsub hU hN
  have hinner : (inner M U).ncard ≤ 1 := by
    refine (ncard_le_one (finite_inner M U)).2 ?_
    have key : ∀ c ∈ inner M U, c ∈ M.curves ∧ (c ∩ D).Nonempty := fun c hc => by
      refine ⟨hc.1, by_contra fun hcD => ?_⟩
      obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c hc.1).isConnected.nonempty
      exact (mem_region.1 (subset_region hU (hc.2 hy))).2 c ⟨hc.1, hcD⟩ hy
    exact fun a ha b hb => hone (key a ha) (key b hb)
  exact ⟨U, (hP.movePiece_iff M U hag.1).2 hinner, hag, f, isotopicThrough_fixing_mono hsup hf,
    isotopicThrough_fixing_mono subset_union_right hf, hN⟩

/-- A disc step is a step which keeps the class. -/
theorem IsDiscStep.isStep (hP : IsPieceCount X) (h : IsDiscStep M N) :
    IsStep M N ∧ M.toClass = N.toClass := by
  obtain ⟨U, hU, hag, f, -, hf, hN⟩ := h.exists_isMovePiece hP
  exact ⟨⟨U, hU, hag⟩, Quotient.sound (show Marking.Isotopic M N from
    ⟨⟨f, hf.mem_left⟩, Homeomorph.mem_isotopicToOne.2 hf, hN⟩)⟩

/-- **Isotopic markings are joined by steps inside their class.** -/
theorem exists_chain_isStep_of_toClass_eq [FiniteDimensional ℝ E] (hP : IsPieceCount X)
    (hS : IsOfType S g n 0) (h : M.toClass = N.toClass) :
    Relation.ReflTransGen (fun A B : Marking X => IsStep A B ∧ A.toClass = B.toClass) M N := by
  have hchain := exists_chain_isDiscStep hS h
  clear h
  induction hchain with
  | refl => exact .refl
  | tail _ hAB ih => exact ih.tail (hAB.isStep hP)

end BordismPresentation.Markings
