/-
Standard markings are joined once those which agree outside the place of a move are.
-/
import Canon.Lemmas.BordismPresentation.Markings.Diagram
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.Lemmas.BordismPresentation.Markings.Main
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.BordismPresentation.Markings.Reseam
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces

/-!
# Reduction of connectivity to one piece

Two standard markings with the same curves and points are joined when standard markings agreeing
outside one pair of pants are: the seams are changed one pair of pants at a time.  A chain of
arbitrary moves is followed by standard markings with the curves and points of its markings, each
the splice of the last one with any standard marking inside the piece that changes.  So all
standard markings are joined once those which agree outside the place of a move are.

## Main results

* `BordismPresentation.Markings.isStandard_iff`, `BordismPresentation.Markings.isStandard_splice`
* `BordismPresentation.Markings.isJoined_of_curves_points_eq`
* `BordismPresentation.Markings.isJoined_of_local`
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M N : Marking X} {U : Set S} {D : Set (Set S)}

/-- A marking is standard when each of its pairs of pants has standard seams. -/
theorem isStandard_iff : M.IsStandard ↔ ∀ P, IsPants M P → IsStandardPants M P := by
  constructor
  · intro h P hP
    obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
    obtain ⟨φ, hφ, hyφ⟩ := h y (subset_region hP hy)
    exact ⟨φ, hφ, (eq_connectedComponentIn_of_mem hφ.1.2.2.1 hyφ).trans
      (eq_connectedComponentIn_of_mem hP hy).symm⟩
  · intro h x hx
    obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M hx
    obtain ⟨φ, hφ, hφP⟩ := h P hP
    exact ⟨φ, hφ, hφP.symm ▸ hxP⟩

/-- The splice of standard markings is standard. -/
theorem isStandard_splice (h : Compatible D U M N) (hM : M.IsStandard) (hN : N.IsStandard) :
    (splice h).IsStandard := by
  refine isStandard_iff.2 fun P hP => ?_
  rcases hP.subset_or_disjoint (agreeOutside_splice h).2.1 with hPU | hd
  · have hPN := (isStandardPants_splice_iff h hPU).1.1 hP
    exact isStandardPants_splice_inside h hPN hPU (isStandard_iff.1 hN P hPN)
  · have hPM := (isStandardPants_iff_of_agreeOutside (agreeOutside_splice h) hd).1.2 hP
    exact isStandardPants_splice_outside h hPM hd (isStandard_iff.1 hM P hPM)

/-- A pair of pants contains no curve. -/
theorem inner_isPants {P : Set S} (hP : IsPants M P) : inner M P = ∅ := by
  refine eq_empty_of_forall_notMem fun c hc => ?_
  obtain ⟨p, hp⟩ := curve_nonempty M hc.1
  exact (mem_region.1 (subset_region hP (hc.2 hp))).2 c hc.1 hp

/-- Markings with the same curves, points and seams in every pair of pants are equal. -/
theorem eq_of_seamsIn_eq (hc : N.curves = M.curves) (hp : N.points = M.points)
    (hs : ∀ P, IsPants M P → seamsIn M.seams P = seamsIn N.seams P) : M = N := by
  refine Marking.ext hc.symm hp.symm (Set.ext fun A => ⟨fun hA => ?_, fun hA => ?_⟩)
  · obtain ⟨x, hxA, hx⟩ := M.seam_meets A hA
    obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M hx
    exact ((Set.ext_iff.1 (hs P hP) A).1 ⟨hA, x, hxA, hxP⟩).1
  · obtain ⟨x, hxA, hx⟩ := N.seam_meets A hA
    obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M (hc ▸ hx)
    exact ((Set.ext_iff.1 (hs P hP) A).2 ⟨hA, x, hxA, hxP⟩).1

variable [FiniteDimensional ℝ E] [T2Space S] {g n : ℕ} (hS : IsOfType S g n 0)
include hS

/-- Standard markings with the same curves and points are joined, when standard markings which
agree outside one pair of pants are. -/
theorem isJoined_of_curves_points_eq {p : Set S → Prop} (hloc : IsLocallyJoined X p)
    (hp : ∀ P, IsPants N P → p P) (hM : M.IsStandard) (hN : N.IsStandard)
    (hc : N.curves = M.curves) (hpt : N.points = M.points) : IsJoined M N := by
  suffices key : ∀ F : Set (Set S), F.Finite → ∀ A : Marking X, A.IsStandard →
      N.curves = A.curves → N.points = A.points →
      (∀ P, IsPants A P → P ∉ F → seamsIn A.seams P = seamsIn N.seams P) → IsJoined A N from
    key _ (finite_isPants M hS) M hM hc hpt fun P hP hPF => absurd hP hPF
  intro F hF
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    intro A hA hcA hpA hsA
    obtain rfl := eq_of_seamsIn_eq hcA hpA fun P hP => hsA P hP (notMem_empty P)
    exact .refl hA
  | @insert Q F _ _ ih =>
    intro A hA hcA hpA hsA
    by_cases hQ : IsPants A Q
    · have h : Compatible (outer A Q) Q A N := compatible_of_eq hQ.isAdapted hcA hpA
      have hB := isStandard_splice h hA hN
      have hQN : IsPants N Q := show IsCutComponent I N.curves Q from hcA.symm ▸ hQ
      have hcB : N.curves = (splice h).curves := by
        show N.curves = {c ∈ A.curves | ¬ c ⊆ Q} ∪ {c ∈ N.curves | c ⊆ Q}
        rw [hcA]
        ext c
        simp only [mem_union, mem_ofPred_eq]
        tauto
      have hpB : N.points = (splice h).points := by
        show N.points = (A.points \ Q) ∪ (N.points ∩ Q)
        rw [hpA, sdiff_union_inter]
      refine IsJoined.trans (hloc Q A _ (hp Q hQN) hA hB (agreeOutside_splice h))
        (ih _ hB hcB hpB fun P hP hPF => ?_)
      have hPA : IsPants A P := show IsCutComponent I A.curves P from hcA ▸ hcB.symm ▸ hP
      show seamsIn ((A.seams \ seamsIn A.seams Q) ∪ seamsIn N.seams Q) P = seamsIn N.seams P
      by_cases e : P = Q
      · subst e
        exact Compatible.seamsIn_inside Subset.rfl
      · rw [h.seamsIn_outside hPA ((eq_or_disjoint hQ hPA).resolve_left e)]
        exact hsA P hPA (by simp [e, hPF])
    · exact ih A hA hcA hpA fun P hP hPF => hsA P hP
        (by rintro (rfl | h); exacts [hQ hP, hPF h])

/-- **Reduction of connectivity.**  Any two standard markings are joined, when the nerves of the
pieces are as in completeness and standard markings which agree outside the place of a move are
joined. -/
theorem isJoined_of_local (hnerve : HasNerve X) (hloc : IsLocallyJoined X Marking.IsMovePiece)
    (hM : M.IsStandard) (hN : N.IsStandard) : IsJoined M N := by
  have hU := isAdapted_interior (isConnected_interior X hS) M
  suffices key : ∀ a b : Rel (I.interior S) M, ∀ _ : (relGraph (I.interior S) M).Walk a b,
      ∀ A B : Marking X, A.IsStandard → A.curves = a.1.curves → A.points = a.1.points →
        B.IsStandard → B.curves = b.1.curves → B.points = b.1.points → IsJoined A B by
    obtain ⟨w⟩ := (isSimplyConnectedWith_relCells (isPieceCount X) hS hnerve hU).1
      ⟨M, agreeOutside_refl hU⟩ ⟨N, agreeOutside_interior (isConnected_interior X hS) M N⟩
    exact key _ _ w M N hM rfl rfl hN rfl rfl
  intro a b w
  induction w with
  | nil =>
    intro A B hA hcA hpA hB hcB hpB
    refine isJoined_of_curves_points_eq hS hloc (fun P hP => ?_) hA hB (hcB.trans hcA.symm)
      (hpB.trans hpA.symm)
    refine ((isPieceCount X).movePiece_iff B P hP.isAdapted).2 ?_
    rw [inner_isPants hP]
    simp
  | @cons a c b hac _ ih =>
    intro A B hA hcA hpA hB hcB hpB
    obtain ⟨V, -, hV, hag⟩ := hac.2
    obtain ⟨C₀, hcC, hpC, hC₀⟩ := exists_forall_isStandardPants c.1
    have h : Compatible (outer a.1 V) V A C₀ :=
      have hac := compatible_of_agreeOutside hag
      ⟨hac.cut, hcA ▸ hac.left, hcC ▸ hac.right,
        fun d hd => by rw [hpA, hpC]; exact hac.points_eq d hd⟩
    have hC := isStandard_splice h hA (isStandard_iff.2 hC₀)
    refine IsJoined.trans (hloc V A _ hV hA hC (agreeOutside_splice h))
      (ih _ B hC ?_ ?_ hB hcB hpB)
    · show {d ∈ A.curves | ¬ d ⊆ V} ∪ {d ∈ C₀.curves | d ⊆ V} = c.1.curves
      rw [hcA, hcC, hag.2.2.1]
      ext d
      simp only [mem_union, mem_ofPred_eq]
      tauto
    · show (A.points \ V) ∪ (C₀.points ∩ V) = c.1.points
      rw [hpA, hpC, hag.2.2.2.1, sdiff_union_inter]

end BordismPresentation.Markings
