/-
Tests of `P'_k`-equivalence of links up to ambient isotopy: in an oriented manifold it is, for
every orientation, the relation by orientation-preserving insertions; it is a relation between
equivalence classes and decreases with `k`; the first terms of the lower central series; a
3-manifold that is not asked to be orientable; the unknot moved to another height, which is
`P'_k`-equivalent to the unknot although the one is not obtained from the other, as they stand,
by the insertion of a braid; concentric circles and the circles clasped by a full twist or by a
commutator of full twists; two links with the same image that differ in the direction or in the
labels of their components; two copies of one knot in the two components of a disconnected
3-manifold, which are not `P'_k`-equivalent for any `k`; the circle around a line and a circle
beside it in space without the line, a connected 3-manifold, which are not `P'_k`-equivalent
for any `k`; the plane, where no two links are `P'_k`-equivalent.
-/
import Canon.Clasper.PureBraidEquivalence
import Canon.Clasper.PureBraid.Sanity
import Canon.Lemmas.Clasper.FullTwistLinking
import Canon.Lemmas.Clasper.PureBraidMirror
import Canon.Lemmas.Manifold.BallChart
import Canon.Manifold.Orientation.Sum
import Canon.Models.AxisCirclesBraid

namespace Clasper.PureBraidEquivalenceSanity

open scoped Manifold ContDiff
open Link

/-! ### The relation -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- Property. Links related by a pure braid of the `k`-th term of the lower central series are
`P'_k`-equivalent. -/
theorem pEquivalentUpToIsotopy_of_isRelatedByBraid {γ γ' : Link I M P c} {k n : ℕ}
    {b : Braid.PureBraidGroup n}
    (hb : (b : Braid.BraidGroup n) ∈ (Braid.PureBraidGroup n).lowerCentralSeries (k - 1))
    (h : γ.IsRelatedByBraid o γ' b) : γ.PEquivalentUpToIsotopy k γ' :=
  h.pEquivalentUpToIsotopy hb

/-- Property (the source's oriented setting). In an oriented manifold two links are
`P'_k`-equivalent exactly when they are related by a braid of the `k`-th term in a cylinder
embedded preserving the orientation, whichever of the orientations is given: a cylinder embedded
by a map that reverses orientation is turned into one embedded by a map that preserves it by the
reflection in the plane of the picture, and the mirror image of a pure braid in the `k`-th term
lies in the same term. -/
theorem pEquivalentUpToIsotopy_iff_exists_isRelatedByBraid (o : Manifold.Orientation I M)
    {γ γ' : Link I M P c} {k : ℕ} :
    γ.PEquivalentUpToIsotopy k γ' ↔ ∃ (n : ℕ) (b : Braid.PureBraidGroup n),
      (b : Braid.BraidGroup n) ∈ (Braid.PureBraidGroup n).lowerCentralSeries (k - 1) ∧
        γ.IsRelatedByBraid o γ' b :=
  Link.pEquivalentUpToIsotopy_iff_exists_isRelatedByBraid o

/-- Property (the orientation plays no part). Whether two links are related by some pure braid of
the `k`-th term does not depend on the orientation of the manifold. -/
theorem exists_isRelatedByBraid_iff_of_orientation (o o' : Manifold.Orientation I M) (k : ℕ)
    (γ γ' : Link I M P c) :
    (∃ (n : ℕ) (b : Braid.PureBraidGroup n),
      (b : Braid.BraidGroup n) ∈ (Braid.PureBraidGroup n).lowerCentralSeries (k - 1) ∧
        γ.IsRelatedByBraid o γ' b) ↔
    ∃ (n : ℕ) (b : Braid.PureBraidGroup n),
      (b : Braid.BraidGroup n) ∈ (Braid.PureBraidGroup n).lowerCentralSeries (k - 1) ∧
        γ.IsRelatedByBraid o' γ' b :=
  (pEquivalentUpToIsotopy_iff_exists_isRelatedByBraid o).symm.trans
    (pEquivalentUpToIsotopy_iff_exists_isRelatedByBraid o')

/-- Property (the insertion of one braid). In an oriented manifold two links are
`P'_k`-equivalent exactly when some links ambient isotopic to them are such that the second is
obtained from the first, as the two stand, by the insertion in a cylinder of a pure braid on some
number `n` of strands that lies in the `k`-th term of the lower central series. -/
theorem pEquivalentUpToIsotopy_iff_exists_isBraidInsertion (o : Manifold.Orientation I M)
    {γ γ' : Link I M P c} {k : ℕ} :
    γ.PEquivalentUpToIsotopy k γ' ↔ ∃ γ₀ γ₀' : Link I M P c, γ.Equivalent γ₀ ∧
      γ'.Equivalent γ₀' ∧ ∃ (n : ℕ) (b : Braid.PureBraidGroup n),
        (b : Braid.BraidGroup n) ∈ (Braid.PureBraidGroup n).lowerCentralSeries (k - 1) ∧
          γ₀.IsBraidInsertion o γ₀' b :=
  Link.pEquivalentUpToIsotopy_iff_exists_isBraidInsertion o

/-- Link. The insertion of a braid in an oriented manifold is a replacement in a cylinder whose
map preserves the orientation. -/
theorem isBraidInsertion_iff_exists_isCylinderReplacement {γ γ' : Link I M P c} {n : ℕ}
    {b : Braid.PureBraidGroup n} :
    γ.IsBraidInsertion o γ' b ↔ ∃ β i, Braid.IsGeometricBraidOf (b : Braid.BraidGroup n) β ∧
      (Manifold.Orientation.euclidean 3).Preserves o i ∧ γ.IsCylinderReplacement γ' n β i :=
  Link.isBraidInsertion_iff_exists_isCylinderReplacement

/-- Property. The relation only depends on the classes of the two links up to ambient
isotopy. -/
theorem pEquivalentUpToIsotopy_congr {γ γ' γ₁ γ₁' : Link I M P c} {k : ℕ}
    (h : γ.Equivalent γ₁) (h' : γ'.Equivalent γ₁') :
    γ.PEquivalentUpToIsotopy k γ' ↔ γ₁.PEquivalentUpToIsotopy k γ₁' := by
  constructor
  · rintro ⟨hE, n, b, hb, γ₀, γ₀', β, i, h0, h0', hrel⟩
    exact ⟨hE, n, b, hb, γ₀, γ₀', β, i, h.symm.trans h0, h'.symm.trans h0', hrel⟩
  · rintro ⟨hE, n, b, hb, γ₀, γ₀', β, i, h0, h0', hrel⟩
    exact ⟨hE, n, b, hb, γ₀, γ₀', β, i, h.trans h0, h'.trans h0', hrel⟩

/-- Property. The relations decrease with `k`: `P'_k'`-equivalent links are `P'_k`-equivalent
for `k ≤ k'`, the lower central series being decreasing. -/
theorem pEquivalentUpToIsotopy_mono {γ γ' : Link I M P c} {k k' : ℕ} (hk : k ≤ k')
    (h : γ.PEquivalentUpToIsotopy k' γ') : γ.PEquivalentUpToIsotopy k γ' :=
  h.mono hk

/-- Value (`k = 1`). The first term of the lower central series is the whole pure braid group:
in an oriented manifold two links are `P'_1`-equivalent exactly when they are related by some
pure braid. -/
theorem pEquivalentUpToIsotopy_one_iff (o : Manifold.Orientation I M) {γ γ' : Link I M P c} :
    γ.PEquivalentUpToIsotopy 1 γ' ↔
      ∃ (n : ℕ) (b : Braid.PureBraidGroup n), γ.IsRelatedByBraid o γ' b :=
  Link.pEquivalentUpToIsotopy_one_iff o

/-- Value (`k = 2`). The second term of the lower central series is the commutator subgroup:
in an oriented manifold two links are `P'_2`-equivalent exactly when they are related by a pure
braid in the commutator subgroup of a pure braid group. -/
theorem pEquivalentUpToIsotopy_two_iff (o : Manifold.Orientation I M) {γ γ' : Link I M P c} :
    γ.PEquivalentUpToIsotopy 2 γ' ↔ ∃ (n : ℕ) (b : Braid.PureBraidGroup n),
      (b : Braid.BraidGroup n) ∈ ⁅Braid.PureBraidGroup n, Braid.PureBraidGroup n⁆ ∧
        γ.IsRelatedByBraid o γ' b :=
  pEquivalentUpToIsotopy_iff_exists_isRelatedByBraid o

/-- Value (`k = 3`). The third term of the lower central series is the commutator of the
commutator subgroup with the pure braid group: in an oriented manifold two links are
`P'_3`-equivalent exactly when they are related by a pure braid in that subgroup. -/
theorem pEquivalentUpToIsotopy_three_iff (o : Manifold.Orientation I M) {γ γ' : Link I M P c} :
    γ.PEquivalentUpToIsotopy 3 γ' ↔ ∃ (n : ℕ) (b : Braid.PureBraidGroup n),
      (b : Braid.BraidGroup n) ∈
          ⁅⁅Braid.PureBraidGroup n, Braid.PureBraidGroup n⁆, Braid.PureBraidGroup n⁆ ∧
        γ.IsRelatedByBraid o γ' b :=
  pEquivalentUpToIsotopy_iff_exists_isRelatedByBraid o

/-- Convention. For `k = 0` the relation is the one for `k = 1`. -/
theorem pEquivalentUpToIsotopy_zero_iff_one {γ γ' : Link I M P c} :
    γ.PEquivalentUpToIsotopy 0 γ' ↔ γ.PEquivalentUpToIsotopy 1 γ' :=
  Iff.rfl

/-- Property. `P'_k`-equivalent links exist only in a manifold of dimension three. -/
theorem finrank_eq_three_of_pEquivalentUpToIsotopy {γ γ' : Link I M P c} {k : ℕ}
    (h : γ.PEquivalentUpToIsotopy k γ') : Module.finrank ℝ E = 3 :=
  h.1

end General

/-! ### A 3-manifold that is not asked to be orientable -/

/-- Example (no orientation is needed). In every nonempty 3-manifold without boundary,
orientable or not, the empty link is `P'_k`-equivalent to itself for every `k`. -/
theorem pEquivalentUpToIsotopy_emptyLink {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Nonempty M]
    {P : Fin 0 × Bool → M} (k : ℕ) (γ : Link (𝓡 3) M P 0) :
    γ.PEquivalentUpToIsotopy k γ := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨i, hi, hinj, -⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) x
  have hc : γ.carrier = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy => by
    rcases mem_carrier.1 hy with ⟨j, -⟩ | ⟨j, -⟩ <;> exact j.elim0
  refine ⟨finrank_euclideanSpace_fin, 0, 1, Subgroup.one_mem _, γ, γ,
    Braid.geometricBraid ([] : List (Fin (0 - 1) × Bool)), i, Equivalent.refl γ,
    Equivalent.refl γ, Braid.isGeometricBraidOf_geometricBraid [], hi.contMDiff,
    fun p => ((hi p).mfderivToContinuousLinearEquiv (by simp)).bijective, hinj.injOn, ?_, ?_, fun j => j.elim0,
    fun j => j.elim0⟩ <;>
    rw [hc, Set.empty_inter, geometricBraid_zero, Set.image_empty]

/-! ### Closed links in Euclidean space -/

section Space

variable {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- Property. Ambient isotopic closed links in `ℝ³` are `P'_k`-equivalent for every `k`; in
particular every closed link in `ℝ³` is `P'_k`-equivalent to itself. -/
theorem pEquivalentUpToIsotopy_of_equivalent {c : ℕ} (k : ℕ)
    {γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c} (h : γ.Equivalent γ') :
    γ.PEquivalentUpToIsotopy k γ' :=
  h.pEquivalentUpToIsotopy k

/-- Example (the ambient isotopies matter). The unknot moved to another height is
`P'_k`-equivalent to the unknot, for every `k`, the two being ambient isotopic; but the unknot
is not obtained from it, as the two links stand, by the insertion of any pure braid on any
number of strands, because the two links do not coincide outside a cylinder. -/
theorem pEquivalentUpToIsotopy_translatedUnknot (k : ℕ) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v 2 ≠ 0) :
    (PureBraidSanity.translatedUnknot v).PEquivalentUpToIsotopy k PureBraidSanity.unknot ∧
      ∀ (n : ℕ) (b : Braid.PureBraidGroup n),
        ¬ (PureBraidSanity.translatedUnknot v).IsBraidInsertion
          (Manifold.Orientation.euclidean 3) PureBraidSanity.unknot b :=
  ⟨pEquivalentUpToIsotopy_of_equivalent k
      (equivalent_iff_isotopic_toLink.2 (Knot.Link.translate_isotopic Knot.unknot v)),
    (PureBraidSanity.isRelatedByBraid_zero_translatedUnknot hv).2⟩

/-- Example (insertion of a braid). The `n` concentric circles are `P'_k`-equivalent to the `n`
circles that contain, bent over half a turn, the geometric braid of a word whose braid lies in
the `k`-th term of the lower central series of the pure braid group on `n` strands. -/
theorem exists_pEquivalentUpToIsotopy_bentBraid {n k : ℕ} (w : List (Fin (n - 1) × Bool))
    (hk : Braid.BraidGroup.mk n (FreeGroup.mk w) ∈
      (Braid.PureBraidGroup n).lowerCentralSeries (k - 1)) :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n,
      PureBraidSanity.IsBentBraid ([] : List (Fin (n - 1) × Bool)) γ ∧
        PureBraidSanity.IsBentBraid w γ' ∧
        γ.PEquivalentUpToIsotopy k γ' := by
  have hw : Braid.strandPerm w = 1 :=
    strandPerm_eq_one_of_mk_eq (b := ⟨_, (Braid.PureBraidGroup n).lowerCentralSeries_antitone
      (Nat.zero_le _) hk⟩) rfl
  exact ⟨_, _, PureBraidSanity.isBentBraid_braidCircles [] Braid.strandPerm_nil,
    PureBraidSanity.isBentBraid_braidCircles w hw, pEquivalentUpToIsotopy_braidCircles hk hw⟩

/-- Example (`k = 1`). Two concentric circles are `P'_1`-equivalent to the two circles that are
clasped by a full twist, the square of the generator of the braid group on two strands. -/
theorem exists_pEquivalentUpToIsotopy_one_fullTwist :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 2,
      PureBraidSanity.IsBentBraid ([] : List (Fin (2 - 1) × Bool)) γ ∧
        PureBraidSanity.IsBentBraid [(0, true), (0, true)] γ' ∧
        γ.PEquivalentUpToIsotopy 1 γ' :=
  exists_pEquivalentUpToIsotopy_bentBraid (k := 1) _
    (mk_mem_pureBraidGroup (strandPerm_pair 0 true true))

/-- Example (`k = 1`: every pure braid). Two concentric circles and the two circles that carry
the full twist, bent over half a turn, are `P'_1`-equivalent. -/
theorem pEquivalentUpToIsotopy_one_braidCircles_fullTwist {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)} :
    (Link.ofLink (braidCircles ([] : List (Fin (2 - 1) × Bool)) Braid.strandPerm_nil) :
        Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 2).PEquivalentUpToIsotopy 1
      (Link.ofLink (braidCircles ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        (strandPerm_pair 0 true true))) :=
  pEquivalentUpToIsotopy_braidCircles (k := 1)
    (mk_mem_pureBraidGroup (strandPerm_pair 0 true true)) _

/-- Example (`k = 2`). Three concentric circles are `P'_2`-equivalent to the three circles that
contain the commutator of the full twist of the first two strands and the full twist of the
last two. -/
theorem exists_pEquivalentUpToIsotopy_two_commutator :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 3,
      PureBraidSanity.IsBentBraid ([] : List (Fin (3 - 1) × Bool)) γ ∧
        PureBraidSanity.IsBentBraid [(0, true), (0, true), (1, true), (1, true), (0, false),
          (0, false), (1, false), (1, false)] γ' ∧
        γ.PEquivalentUpToIsotopy 2 γ' :=
  exists_pEquivalentUpToIsotopy_bentBraid (k := 2) _
    (mk_commutatorWord_mem (u := [(0, true), (0, true)]) (v := [(1, true), (1, true)])
      (strandPerm_pair 0 true true) (strandPerm_pair 1 true true))

/-- Non-example (`k = 1` is weaker than `k = 2`). Two concentric circles and the two circles clasped
by a full twist are `P'_1`-equivalent and are `P'_k`-equivalent for no `k ≥ 2`: commutators of
pure braids do not change the linking number of two components, and the full twist does. -/
theorem exists_pEquivalentUpToIsotopy_one_not_two :
    ∃ γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 2,
      PureBraidSanity.IsBentBraid ([] : List (Fin (2 - 1) × Bool)) γ ∧
        PureBraidSanity.IsBentBraid [(0, true), (0, true)] γ' ∧
        γ.PEquivalentUpToIsotopy 1 γ' ∧
        ∀ k, 2 ≤ k → ¬ γ.PEquivalentUpToIsotopy k γ' :=
  ⟨_, _, PureBraidSanity.isBentBraid_braidCircles [] Braid.strandPerm_nil,
    PureBraidSanity.isBentBraid_braidCircles _ (strandPerm_pair 0 true true),
    pEquivalentUpToIsotopy_braidCircles (k := 1)
      (mk_mem_pureBraidGroup (strandPerm_pair 0 true true)) _,
    fun _ hk => Clasper.not_pEquivalentUpToIsotopy_fullTwist hk⟩

/-- Property (`k ≥ 2`). In Euclidean space `P'_k`-equivalent links have, for `k ≥ 2`, the same
Gauss linking integral of every two circle components. -/
theorem pEquivalentUpToIsotopy_two_linkingIntegral_eq {a c : ℕ}
    {P : Fin a × Bool → EuclideanSpace ℝ (Fin 3)} {k : ℕ}
    {γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c} (hk : 2 ≤ k)
    (h : γ.PEquivalentUpToIsotopy k γ') {j l : Fin c} (hjl : j ≠ l) :
    Knot.linkingIntegral (γ'.toFun j) (γ'.toFun l) =
      Knot.linkingIntegral (γ.toFun j) (γ.toFun l) :=
  h.linkingIntegral_eq hk hjl

/-- Non-example (the directions of the components count). Two circles clasped by a full twist,
and the same two circles with the first run backwards, have the same image and are
`P'_k`-equivalent for no `k ≥ 2`: their linking integrals are opposite and not zero. A relation
that compared the links outside the cylinder as subsets only would relate them by the braid
without strands. -/
theorem not_pEquivalentUpToIsotopy_reversedComponent :
    let L := braidCircles ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
      (strandPerm_pair 0 true true)
    (Link.ofLink (L.reorient fun j => j == 0) :
        Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 2).carrier =
      (Link.ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 2).carrier ∧
      ∀ k, 2 ≤ k → ¬ (Link.ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 2).PEquivalentUpToIsotopy
        k (Link.ofLink (L.reorient fun j => j == 0)) := by
  intro L
  refine ⟨?_, fun k hk h => ?_⟩
  · rw [carrier_eq_toLink_carrier, carrier_eq_toLink_carrier]
    exact Knot.Link.carrier_reorient L _
  · have e : Knot.linkingIntegral (fun s => L 0 (-s)) (L 1) = Knot.linkingIntegral (L 0) (L 1) :=
      h.linkingIntegral_eq hk (show (0 : Fin 2) ≠ 1 by decide)
    rw [Knot.linkingIntegral_comp_neg_left _ (L.periodic 0)] at e
    have hpos := linkingIntegral_braidCircles_fullTwist_pos
    linarith

end Space

/-! ### The labels of the components -/

section Labels

/-- The circle around the vertical axis and the circle beside it, as the two labelled components
of one link in space without the axis. -/
noncomputable def axisPair : Link (𝓡 3) offAxis (fun e : Fin 0 × Bool => e.1.elim0) 2 :=
  Link.ofLink
    { toFun := ![roundCircle.toFun 0, sideCircle.toFun 0]
      isManifold := roundCircle.toLink.isManifold
      t2Space := roundCircle.toLink.t2Space
      contMDiff' := Fin.forall_fin_two.2
        ⟨roundCircle.toLink.contMDiff 0, sideCircle.toLink.contMDiff 0⟩
      periodic' := Fin.forall_fin_two.2
        ⟨roundCircle.toLink.periodic 0, sideCircle.toLink.periodic 0⟩
      mfderiv_ne_zero' := Fin.forall_fin_two.2
        ⟨roundCircle.toLink.mfderiv_ne_zero 0, sideCircle.toLink.mfderiv_ne_zero 0⟩
      injective' := by
        have hne : ∀ s t, roundCircle.toFun 0 s ≠ sideCircle.toFun 0 t := fun s t h => by
          have h0 := congrArg (fun x : offAxis => (x : EuclideanSpace ℝ (Fin 3)) 0) h
          rw [roundCircle_apply, sideCircle_apply] at h0
          have hs := Real.cos_le_one s
          have ht := Real.neg_one_le_cos t
          simp at h0
          linarith
        intro i j s t h
        fin_cases i <;> fin_cases j
        · exact ⟨rfl, (roundCircle.toLink.injective h).2⟩
        · exact absurd h (hne s t)
        · exact absurd h.symm (hne t s)
        · exact ⟨rfl, (sideCircle.toLink.injective h).2⟩ }

/-- Non-example (the labels count, for every `k`). The link of the circle around the axis and the
circle beside it, and the same link with its two labels exchanged, have the same image and are
`P'_k`-equivalent for no `k`: the first components do not go equally often around the axis. -/
theorem not_pEquivalentUpToIsotopy_relabelled :
    (Link.ofLink (axisPair.toLink.reindex (Equiv.swap 0 1)) :
        Link (𝓡 3) offAxis (fun e : Fin 0 × Bool => e.1.elim0) 2).carrier = axisPair.carrier ∧
      ∀ k, ¬ axisPair.PEquivalentUpToIsotopy k
        (Link.ofLink (axisPair.toLink.reindex (Equiv.swap 0 1))) := by
  refine ⟨?_, fun k h => not_sameWinding_roundCircle_sideCircle
    (h.sameWinding continuous_axisAngle 0)⟩
  ext x
  simp only [mem_carrier]
  refine or_congr Iff.rfl ⟨?_, ?_⟩ <;> rintro ⟨j, t, ht⟩
  · exact ⟨Equiv.swap 0 1 j, t, ht⟩
  · refine ⟨Equiv.swap 0 1 j, t, ?_⟩
    show axisPair.toFun (Equiv.swap 0 1 (Equiv.swap 0 1 j)) t = x
    rw [Equiv.swap_apply_self]
    exact ht

end Labels

/-! ### Two copies of space -/

/-- Non-example in a 3-manifold. In the disjoint union of two copies of Euclidean `3`-space, the
knot `t ↦ (cos t, sin 2t, sin t)` in the first copy and the same knot in the second copy are
links of one pattern that are not `P'_k`-equivalent, for any `k`: they are
related by no pure braid. -/
theorem not_pEquivalentUpToIsotopy_inlKnot_inrKnot :
    (∀ t, PureBraidSanity.inlKnot.toFun 0 t =
        Sum.inl !₂[Real.cos t, Real.sin (2 * t), Real.sin t]) ∧
      (∀ t, PureBraidSanity.inrKnot.toFun 0 t =
        Sum.inr !₂[Real.cos t, Real.sin (2 * t), Real.sin t]) ∧
      ∀ k, ¬ PureBraidSanity.inlKnot.PEquivalentUpToIsotopy k PureBraidSanity.inrKnot :=
  ⟨PureBraidSanity.inlKnot_apply, PureBraidSanity.inrKnot_apply, fun _ h => by
    obtain ⟨_, b, _, hrel⟩ := h.exists_isRelatedByBraid
      ((Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3))
    exact PureBraidSanity.not_isRelatedByBraid_inlKnot_inrKnot _ b hrel⟩

/-! ### Space without a line -/

/-- Non-example in a connected 3-manifold, for every `k`. Space without the vertical axis is
connected. There the unit circle around the axis, `t ↦ (cos t, sin t, 0)`, and the unit circle
beside the axis, `t ↦ (3 + cos t, sin t, 0)`, are `P'_k`-equivalent for no `k` and no
number of strands: the first circle goes once around the axis and the second does not, and neither
the insertion of a pure braid, which changes a link inside a cylinder only, nor an ambient
isotopy changes how often a closed component goes around the axis. -/
theorem not_pEquivalentUpToIsotopy_roundCircle_sideCircle :
    ConnectedSpace offAxis ∧
      (∀ t, ((roundCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) =
        !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, ((sideCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) =
        !₂[3 + Real.cos t, Real.sin t, 0]) ∧
      ∀ k, ¬ roundCircle.PEquivalentUpToIsotopy k sideCircle :=
  ⟨inferInstance, roundCircle_apply, sideCircle_apply,
    Clasper.not_pEquivalentUpToIsotopy_roundCircle_sideCircle⟩

/-- Non-example (`k = 2`). It is not true that any two knots of a 3-manifold are
`P'_2`-equivalent: the relation excludes something in dimension three, as the circle around the
axis and the circle beside it show. -/
theorem exists_not_pEquivalentUpToIsotopy_two :
    ¬ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (P : Fin 0 × Bool → M)
      (γ γ' : Link (𝓡 3) M P 1), γ.PEquivalentUpToIsotopy 2 γ' := fun h =>
  Clasper.not_pEquivalentUpToIsotopy_roundCircle_sideCircle 2
    (h offAxis _ roundCircle sideCircle)

/-! ### The plane -/

/-- Non-example. In the plane no two links are `P'_k`-equivalent, not even a link and itself:
the cylinder does not embed. -/
theorem not_pEquivalentUpToIsotopy_plane {a c : ℕ}
    {P : Fin a × Bool → EuclideanSpace ℝ (Fin 2)} (k : ℕ)
    (γ γ' : Link (𝓡 2) (EuclideanSpace ℝ (Fin 2)) P c) :
    ¬ γ.PEquivalentUpToIsotopy k γ' := by
  rintro ⟨hE, -⟩
  rw [finrank_euclideanSpace_fin] at hE
  exact absurd hE (by norm_num)

end Clasper.PureBraidEquivalenceSanity
