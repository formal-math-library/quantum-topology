/-
A surface with two incoming strings and an odd amplitude.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Parity
import Canon.Lemmas.OpenClosedTFT.AnnulusSurfaces

/-!
# An odd topological metric

An annulus with an open string on one boundary circle, and the other circle as a closed string: both
strings come in. Its amplitude is odd and different from zero.

## Main definitions and results

* `ComplementaryLemmas.Clifford.ringSurface`: the surface.
* `ComplementaryLemmas.Clifford.odd_ringSurface`: its amplitude.
-/

open Set Surface.CutExamples
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface _root_.OpenClosedTFT
open OpenClosedAnnulus

variable {L : Type*}

/-- The pieces of `ringSurface`: an interval of the lower circle, the rest of this circle, and the
upper circle. -/
def ringPiece : Fin 3 → Piece Annulus
  | 0 => (annulusEdge 0 1, Sum.inr (annulusPt 0, annulusPt 1))
  | 1 => (annulusEdge 1 (2 * Real.pi), Sum.inr (annulusPt 1, annulusPt 0))
  | 2 => (range annulusTopPt, Sum.inl true)

/-- The labels of `ringSurface`. -/
def ringLabel (c : L) : Fin 3 → Option L
  | 0 => none
  | 1 => some c
  | 2 => none

theorem eq_of_mem_ringPiece {z : Annulus} (hz : z ∈ annulusEdge 0 1 ∩ annulusEdge 1 (2 * Real.pi)) :
    z = annulusPt 0 ∨ z = annulusPt 1 := by
  have h3 := three_lt_two_pi
  rcases mem_inter_annulusEdge (by norm_num) (by norm_num) (by norm_num) (by linarith) le_rfl hz
    with
    ⟨-, h⟩ | ⟨-, -, h⟩
  · exact Or.inr h
  · exact Or.inl h

/-- The annulus with an interval of the lower circle as an incoming open string and with the upper
circle as an incoming closed string. -/
def ringSurface (c : L) : OpenClosedBorderedSurface.{0} L where
  W := Annulus
  orientation := annulusOrientation
  n := 3
  piece := ringPiece
  label := ringLabel c
  isPieceOf := by
    have h3 := three_lt_two_pi
    intro i
    fin_cases i
    · exact isPieceOf_annulusEdge (by norm_num) (by norm_num) (by linarith) (by linarith)
    · have h := isPieceOf_annulusEdge (a := 1) (b := 2 * Real.pi) (by norm_num) (by linarith) le_rfl
        (by linarith)
      rwa [annulusPt_two_pi] at h
    · exact ⟨annulusTopPt 0, annulusTopPt_mem_boundary 0,
        connectedComponentIn_boundary_annulusTopPt 0⟩
  boundary_subset := by
    rw [boundary_annulus_eq]
    rintro z (⟨t₀, rfl⟩ | hz)
    · obtain ⟨t, ht, e⟩ := exists_mem_Ico_annulusPt t₀
      rw [e]
      rcases le_total t 1 with h1 | h1
      · exact mem_iUnion.2 ⟨0, t, ⟨ht.1, h1⟩, rfl⟩
      · exact mem_iUnion.2 ⟨1, t, ⟨h1, ht.2.le⟩, rfl⟩
    · exact mem_iUnion.2 ⟨2, hz⟩
  meet := by
    intro i j hij z hz
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨eq_of_mem_ringPiece hz, by simp [ringLabel]⟩
    · exact (not_mem_edge_top hz).elim
    · exact ⟨(eq_of_mem_ringPiece hz.symm).symm, by simp [ringLabel]⟩
    · exact absurd rfl hij
    · exact (not_mem_edge_top hz).elim
    · exact (not_mem_edge_top hz.symm).elim
    · exact (not_mem_edge_top hz.symm).elim
    · exact absurd rfl hij
  ends_subset := by
    have h3 := three_lt_two_pi
    intro i z hz
    fin_cases i
    · rcases hz with rfl | rfl
      · exact ⟨1, by decide, annulusPt_two_pi ▸ right_mem_annulusEdge (by linarith)⟩
      · exact ⟨1, by decide, left_mem_annulusEdge (by linarith)⟩
    · rcases hz with rfl | rfl
      · exact ⟨0, by decide, right_mem_annulusEdge (by norm_num)⟩
      · exact ⟨0, by decide, left_mem_annulusEdge (by norm_num)⟩
    · exact absurd hz (Set.notMem_empty z)

/-- The interval comes in. -/
theorem isString_ringSurface (c : L) : IsString (ringSurface c) true (some (c, c)) (0 : Fin 3) :=
  ⟨rfl, OpenClosedAnnulusStrip.hasDirection_edge (by norm_num) (by norm_num), rfl, _, _, _, rfl,
    ⟨(1 : Fin 3), annulusPt_two_pi ▸ right_mem_annulusEdge (by linarith [three_lt_two_pi]), rfl⟩,
    (1 : Fin 3), left_mem_annulusEdge (by linarith [three_lt_two_pi]), rfl⟩

/-- The interval and the upper circle are the strings. -/
theorem isEnumeration_ringSurface (c : L) :
    IsEnumeration (ringSurface c) ![some (c, c), none] (fun j : Fin 0 => j.elim0)
      (![0, 2] : Fin 2 → Fin 3) fun j => j.elim0 := by
  have hall : ∀ k : Fin 3, ringLabel c k = none → k = 0 ∨ k = 2 := fun k hk => by
    fin_cases k
    exacts [Or.inl rfl, absurd hk (Option.some_ne_none c), Or.inr rfl]
  refine ⟨(by decide : Function.Injective (![0, 2] : Fin 2 → Fin 3)),
    Function.injective_of_subsingleton _, fun i => ?_, fun j => j.elim0, fun k s hk => ?_,
    fun k s hk => ?_⟩
  · fin_cases i
    · exact isString_ringSurface c
    · exact ⟨rfl, rfl, rfl⟩
  · rcases hall k hk.1 with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rcases hall k hk.1 with rfl | rfl
    · exact (OpenClosedAnnulusStrip.not_both_directions ⟨(isString_ringSurface c).2.1, hk.2.1⟩).elim
    · exact Bool.noConfusion (hk.2.1 : true = false)

/-- **An odd topological metric.** -/
theorem odd_ringSurface (c : L) {K : Kernel (Open ![some (c, c), none])
    (Open fun j : Fin 0 => (j.elim0 : Option (L × L)))}
    (hK : IsAmplitude (ringSurface c) (![0, 2] : Fin 2 → Fin 3) (fun j => j.elim0) K) :
    allSign K = sgn 1 • K ∧ K ≠ 0 := by
  obtain ⟨π, hπ, -⟩ := exists_run (isEnumeration_ringSurface c)
  have hone : ∀ i : Open ![some (c, c), none], i.1 = 0 := fun ⟨i, hi⟩ => by
    fin_cases i
    · rfl
    · cases hi
  have hcard : Fintype.card (Open ![some (c, c), none]) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨0, rfl⟩, fun i => Subtype.ext (hone i)⟩
  have : Subsingleton
      (Open ![some (c, c), none] ⊕ Open fun j : Fin 0 => (j.elim0 : Option (L × L))) :=
    ⟨fun s t => by
      rcases s with i | ⟨j, -⟩
      · rcases t with k | ⟨j, -⟩
        · exact congrArg _ (Subtype.ext ((hone i).trans (hone k).symm))
        · exact j.elim0
      · exact j.elim0⟩
  have hloop : ¬ HasLoop (ringSurface c) := by
    rintro ⟨k, hk, he⟩
    change Fin 3 at k
    fin_cases k
    · exact hk rfl
    · exact (insert_nonempty (annulusPt 1) {annulusPt 0}).ne_empty he
    · exact hk rfl
  refine ⟨?_, hK.ne_zero hloop⟩
  rw [hK.allSign_eq hπ, Subsingleton.elim π 1, hcard]
  simp

end ComplementaryLemmas.Clifford
