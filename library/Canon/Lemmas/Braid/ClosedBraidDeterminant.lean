/-
Seifert matrices of closed braids and the Burau matrix at `t = -1`.
-/
import Canon.Lemmas.Alexander.MeridianSquares
import Canon.Lemmas.Braid.ArtinDoubleCover
import Canon.Lemmas.Braid.ClosedBraid.SeifertSurface
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosedBraidMeridian
import Canon.Lemmas.Braid.ClosedBraidTubeMeridian
import Canon.Lemmas.Burau.ColouringGroupCard
import Canon.Lemmas.Knot.ComponentLinking
import Canon.Lemmas.Knot.SeifertLinkDuality
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Knot.SeifertMatrixLinkExistence

/-!
# Seifert matrices of closed braids

Let `L` be the closed braid of a non-empty word `w` on `N + 1` strands, `β` the braid of `w` and
`A` a Seifert matrix of `L`.  The symmetrised matrix `A + Aᵀ` and the Burau matrix of `β` at
`t = -1` have the same determinant up to sign:
`|det (A + Aᵀ)| = |Burau.alex (-1) 1 β|`.

Both numbers are the order of one abelian group, or both are zero and the group is infinite.
The group of `L` has the presentation by the Artin relators of `w`, whose generators are inverses
of meridians of the components
(`Braid.IsClosedBraidFrom.exists_mulEquiv_presentedGroup_meridianClass`).  The Seifert matrix
gives a surjection `φ` from the group of `L` to the integers that takes the values `± 1` on the
meridians and whose Alexander module is presented by `T A - Aᵀ`
(`Knot.IsSeifertMatrix.exists_surjective_isPresentationMatrix`).  Modulo `T + 1` this module has
`|det (A + Aᵀ)|` elements, or is infinite if the determinant is zero.  It is the abelianised
kernel of `φ` modulo `2`, modulo the squares of the generators
(`Alexander.Module.nonempty_addEquiv_abelianization_of_meridians`), which is the colouring group
of the braid (`Braid.nonempty_addEquiv_abelianization_of_isConj`), and the colouring group has
`|Burau.alex (-1) 1 β|` elements, or is infinite if this number is zero
(`Burau.natCard_quotient_colouringRelations`).

## Main results

* `Braid.IsClosedBraidFrom.exists_isPresentationMatrix_addEquiv`: the colouring group as the
  Alexander module of a Seifert matrix modulo `T + 1`.
* `Braid.IsClosedBraidFrom.natAbs_det_add_transpose_eq_natAbs_alex`: the two determinants.
* `Braid.IsClosedBraid.exists_isSeifertMatrix_of_word`: every closed braid has a Seifert matrix.
-/

open scoped Manifold LaurentPolynomial Matrix
open LaurentPolynomial Multiplicative FundamentalGroup

namespace FreeGroup

/-- A word that lists letters, each followed by its inverse, represents the neutral element of
the free group. -/
theorem mk_flatMap_pair {α : Type*} (l : List α) :
    FreeGroup.mk (l.flatMap fun i => [(i, true), (i, false)]) = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih, mul_one]
    exact mul_inv_cancel (FreeGroup.of a)

end FreeGroup

namespace Braid

open Knot

/-- **The colouring group of a closed braid and the Alexander module of a Seifert matrix.**  Let
`L` be the closed braid of a non-empty word `w` on `N + 1` strands and `A` a Seifert matrix of
`L`.  Some surjection `φ` of the group of `L` onto the integers has an Alexander module that is
presented by `T A - Aᵀ` and whose quotient by `T + 1` is the colouring group of the braid. -/
theorem IsClosedBraidFrom.exists_isPresentationMatrix_addEquiv {N m : ℕ}
    {w : List (Fin (N + 1 - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {f : Fin m → Fin (N + 1)} (hw : w ≠ []) (hL : IsClosedBraidFrom w f L) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : Knot.IsSeifertMatrix L A) :
    ∃ (y : L.complement) (φ : FundamentalGroup L.complement y →* Multiplicative ℤ)
      (hφ : Function.Surjective φ),
      _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ hφ)
          ((T 1 : ℤ[T;T⁻¹]) • A.map C - A.transpose.map C) ∧
        Nonempty ((Fin (N + 1) → ℤ) ⧸
            Burau.colouringRelations (BraidGroup.mk (N + 1) (FreeGroup.mk w)) ≃+
          Alexander.Module φ hφ ⧸ (Ideal.span {(T 1 + 1 : ℤ[T;T⁻¹])} • ⊤ :
            Submodule ℤ[T;T⁻¹] (Alexander.Module φ hφ))) := by
  classical
  have hL' : IsClosedBraid w L := ⟨f, hL⟩
  have hm : 0 < m := by
    obtain ⟨c, -, -⟩ := hL.1 0
    exact c.pos
  have hpc : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (hL'.exists_mulEquiv_presentedGroup hw).1
  -- the base point of the Alexander module of the Seifert matrix
  obtain ⟨y, hD⟩ := hA.exists_surjective_isPresentationMatrix hm
  -- the presentation of the group, carried to this base point
  obtain ⟨T, y₀, e₀, -, hmer₀⟩ := hL.exists_mulEquiv_presentedGroup_meridianClass hw
  let q : Path y₀ y := PathConnectedSpace.somePath _ _
  set e : PresentedGroup (Set.range (artinRelator w)) ≃* FundamentalGroup L.complement y :=
    e₀.trans (fundamentalGroupMulEquivOfPath q) with he
  have hmer : ∀ (c : Fin m) (k : Fin (N + 1)), (strandPerm w).SameCycle (f c) k →
      ∃ γ : Path (T.basePoint c) y,
        fundamentalGroupMulEquivOfPath γ (T.meridianClass c) = (e (PresentedGroup.of k))⁻¹ := by
    intro c k hk
    obtain ⟨γ, hγ⟩ := hmer₀ c k hk
    refine ⟨γ.trans q, ?_⟩
    rw [fundamentalGroupMulEquivOfPath_trans, hγ, he, MulEquiv.trans_apply, map_inv]
  -- the meridians of the tube at the base point
  let p : ∀ c, Path (T.basePoint c) y := fun c => PathConnectedSpace.somePath _ _
  set μ : Fin m → FundamentalGroup L.complement y :=
    fun c => fundamentalGroupMulEquivOfPath (p c) (T.meridianClass c) with hμdef
  -- the inverse of every generator is conjugate to one of them
  have hconj : ∀ k : Fin (N + 1), ∃ c, IsConj (e (PresentedGroup.of k))⁻¹ (μ c) := by
    intro k
    obtain ⟨c, hc, -⟩ := hL.1 k
    obtain ⟨γ, hγ⟩ := hmer c k hc
    refine ⟨c, ?_⟩
    rw [← hγ]
    exact isConj_fundamentalGroupMulEquivOfPath (T.torusLoop c 1 0) (T.torusLoop c 1 0)
      (fun _ => rfl) γ (p c)
  have hgen : ∀ k : Fin (N + 1),
      e (PresentedGroup.of k) ∈ Subgroup.normalClosure (Set.range μ) := by
    intro k
    obtain ⟨c, hc⟩ := hconj k
    obtain ⟨a, ha⟩ := isConj_iff.1 hc.symm
    have h1 : (e (PresentedGroup.of k))⁻¹ ∈ Subgroup.normalClosure (Set.range μ) := by
      rw [← ha]
      exact Subgroup.Normal.conj_mem inferInstance _
        (Subgroup.subset_normalClosure (Set.mem_range_self c)) a
    simpa using inv_mem h1
  have hall : ∀ z, e z ∈ Subgroup.normalClosure (Set.range μ) := by
    intro z
    have hz : z ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels :=
        Set.range (artinRelator w)))) := by
      rw [PresentedGroup.closure_range_of]
      exact Subgroup.mem_top z
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hgen i
    | one => rw [map_one]; exact one_mem _
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
    | inv a _ ha => rw [map_inv]; exact inv_mem ha
  have hμtop : Subgroup.normalClosure (Set.range μ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨z, rfl⟩ := e.surjective x
    exact hall z
  -- the Alexander module of the Seifert matrix
  obtain ⟨φ, hφ, hφμ, hP⟩ := hD μ hμtop
    (fun k => Link.componentLinkingHom_meridianClass_self T k (p k))
    (fun i k hik => Link.componentLinkingHom_meridianClass_of_ne T hik (p i))
  -- the generators have degree one up to sign
  have hφe : ∀ k : Fin (N + 1), φ (e (PresentedGroup.of k)) = ofAdd 1 ∨
      φ (e (PresentedGroup.of k)) = ofAdd (-1) := by
    intro k
    obtain ⟨c, hc⟩ := hconj k
    obtain ⟨a, ha⟩ := isConj_iff.1 hc
    have h1 : φ (μ c) = (φ (e (PresentedGroup.of k)))⁻¹ := by
      rw [← ha, map_mul, map_mul, map_inv, map_inv, mul_comm, inv_mul_cancel_left]
    have h2 : φ (e (PresentedGroup.of k)) = (φ (μ c))⁻¹ := by rw [h1, inv_inv]
    rcases hφμ c with h | h
    · right
      rw [h2, h]
      rfl
    · left
      rw [h2, h]
      rfl
  have hgtop : Subgroup.normalClosure (Set.range fun k : Fin (N + 1) =>
      e (PresentedGroup.of k)) = ⊤ := by
    rw [eq_top_iff, ← hμtop]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨c, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin (N + 1), (strandPerm w).SameCycle (f c) k := ⟨f c, .refl _ _⟩
    obtain ⟨γ, hγ⟩ := hmer c k hk
    have h1 : IsConj (μ c) (e (PresentedGroup.of k))⁻¹ := by
      rw [← hγ]
      exact isConj_fundamentalGroupMulEquivOfPath (T.torusLoop c 1 0) (T.torusLoop c 1 0)
        (fun _ => rfl) (p c) γ
    obtain ⟨a, ha⟩ := isConj_iff.1 h1.symm
    rw [SetLike.mem_coe, ← ha]
    exact Subgroup.Normal.conj_mem inferInstance _
      (inv_mem (Subgroup.subset_normalClosure (Set.mem_range_self k))) a
  -- the homomorphism to the group with two elements
  let χ : FundamentalGroup L.complement y →* Multiplicative (ZMod 2) :=
    (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp φ
  have hχ : ∀ x, χ x = ofAdd (((toAdd (φ x) : ℤ) : ZMod 2)) := fun x => rfl
  have hχg : ∀ k : Fin (N + 1), χ (e (PresentedGroup.of k)) = ofAdd 1 := by
    intro k
    rw [hχ]
    rcases hφe k with h | h
    · rw [h]
      rfl
    · rw [h]
      rfl
  -- the colouring group is the Alexander module modulo `T + 1`
  obtain ⟨E1⟩ := Alexander.Module.nonempty_addEquiv_abelianization_of_meridians φ hφ χ
    (fun k : Fin (N + 1) => e (PresentedGroup.of k)) hχg hφe hgtop
    (QuotientGroup.mk' ((Subgroup.normalClosure
      (Set.range fun k : Fin (N + 1) => e (PresentedGroup.of k) ^ 2)).subgroupOf χ.ker))
    (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)
  obtain ⟨E2⟩ := nonempty_addEquiv_abelianization_of_isConj w e id
    Function.surjective_id (fun k : Fin (N + 1) => e (PresentedGroup.of k))
    (fun k => Or.inl (IsConj.refl _)) χ hχg
    (QuotientGroup.mk' ((Subgroup.normalClosure
      (Set.range fun k : Fin (N + 1) => e (PresentedGroup.of k) ^ 2)).subgroupOf χ.ker))
    (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)
  exact ⟨y, φ, hφ, hP, ⟨E2.symm.trans E1⟩⟩

/-- **The determinant of a closed braid, from a Seifert matrix and from the Burau matrix.**  Let
`L` be the closed braid of a non-empty word `w` on `N + 1` strands and `A` a Seifert matrix of
`L`.  Then `det (A + Aᵀ)` and the Alexander determinant of the braid of `w` at `t = -1` have the
same absolute value. -/
theorem IsClosedBraidFrom.natAbs_det_add_transpose_eq_natAbs_alex {N m : ℕ}
    {w : List (Fin (N + 1 - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {f : Fin m → Fin (N + 1)} (hw : w ≠ []) (hL : IsClosedBraidFrom w f L) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : Knot.IsSeifertMatrix L A) :
    (A + Aᵀ).det.natAbs =
      (Burau.alex (-1 : ℤˣ) 1 (BraidGroup.mk (N + 1) (FreeGroup.mk w))).natAbs := by
  obtain ⟨y, φ, hφ, hP, ⟨E⟩⟩ := hL.exists_isPresentationMatrix_addEquiv hw hA
  obtain ⟨hcard1, hcard2⟩ := Alexander.natCard_quotient_T_add_one_of_seifert hP
  -- the two orders
  obtain ⟨h1, h2⟩ := Burau.natCard_quotient_colouringRelations
    (BraidGroup.mk (N + 1) (FreeGroup.mk w))
  by_cases hd : (A + Aᵀ).det = 0
  · have hinf := hcard2 hd
    have h0 : Burau.alex (-1 : ℤˣ) 1 (BraidGroup.mk (N + 1) (FreeGroup.mk w)) = 0 := by
      by_contra hne
      have hfin := (h1 hne).1
      exact (not_finite_iff_infinite.2 hinf) (Finite.of_equiv _ E.toEquiv)
    rw [hd, h0]
  · obtain ⟨hfin, hc1⟩ := hcard1 hd
    have hne : Burau.alex (-1 : ℤˣ) 1 (BraidGroup.mk (N + 1) (FreeGroup.mk w)) ≠ 0 := by
      intro h0
      exact (not_finite_iff_infinite.2 (h2 h0)) (Finite.of_equiv _ E.symm.toEquiv)
    rw [← hc1, ← (h1 hne).2]
    exact (Nat.card_congr E.toEquiv).symm

/-- The closed braid of a word in which every generator occurs has a Seifert matrix: it bounds
a connected oriented surface (`Braid.IsClosedBraidFrom.exists_isOrientedSurface`), and such a
surface carries a Seifert matrix
(`Knot.IsSeifertMatrix.IsOrientedSurface.exists_matrix`). -/
theorem IsClosedBraid.exists_isSeifertMatrix {n m : ℕ} (hn : 0 < n)
    {w : List (Fin (n - 1) × Bool)} (hw : ∀ i : Fin (n - 1), ∃ b, (i, b) ∈ w)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ), Knot.IsSeifertMatrix L A := by
  obtain ⟨f, hf⟩ := hL
  obtain ⟨F, ν, hF⟩ := hf.exists_isOrientedSurface hn hw
  obtain ⟨c, -⟩ := (hf.1 ⟨0, hn⟩).exists
  exact hF.exists_matrix c.pos

/-- **Every closed braid has a Seifert matrix.**  The word is lengthened by a letter and its
inverse for every generator, which changes neither the braid nor the isotopy class of its closed
braids; the closed braid of a word in which every generator occurs bounds a connected surface,
and a Seifert matrix is carried along an isotopy. -/
theorem IsClosedBraid.exists_isSeifertMatrix_of_word {n m : ℕ} (hn : 0 < n)
    {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ), Knot.IsSeifertMatrix L A := by
  -- a word of the same braid in which every generator occurs
  set w' : List (Fin (n - 1) × Bool) :=
    w ++ (List.finRange (n - 1)).flatMap fun i => [(i, true), (i, false)] with hw'
  have hmk : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') := by
    rw [hw', ← FreeGroup.mul_mk, FreeGroup.mk_flatMap_pair, mul_one]
  obtain ⟨L', hL', hiso⟩ := hL.exists_isotopic_of_mk_eq hmk
  have hall : ∀ i : Fin (n - 1), ∃ b, (i, b) ∈ w' := fun i =>
    ⟨true, List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, by simp⟩)⟩
  obtain ⟨r, A, F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ :=
    hL'.exists_isSeifertMatrix hn hall
  exact ⟨r, A, exists_seifertSurface_of_isotopic hiso.symm hF hint hedge hν h1 ho hon⟩

end Braid
