/-
Tests for the Kirby moves and for Kirby equivalence of framed links.
-/
import Canon.Kirby.Moves
import Canon.Kirby.BlowUp.Sanity
import Canon.Kirby.HandleSlide.Sanity
import Canon.Knot.IntFramed.Sanity
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Kirby.ClaspLink
import Canon.Lemmas.Kirby.SplitUnknotSphere
import Canon.Lemmas.Knot.LinkingDeterminant

/-!
# Tests for `Kirby.IsMove` and `Kirby.Equivalent`

* Examples of Kirby moves: the insertion and the elimination of a circle with framing `±1` in a
  standard trivial link; the slide of one circle of the Hopf link over the other.
* Non-examples: a circle with another framing; a framed link and itself; a change of the
  orientations or of the labels alone; two framed links whose numbers of components differ by
  more than one; the Hopf slide with a wrong framing; a trefoil, which is knotted, can be
  neither inserted into the empty link nor eliminated, whatever its framing
  (`Kirby.not_isMove_toSphere_empty_leftTrefoil`); a circle of the Hopf link, which is unknotted
  and linked with the other circle, can be neither inserted nor eliminated
  (`Kirby.not_isMove_toSphere_hopfLink`); the clasp component of a link of the type of the
  Whitehead link, which has linking number `0` with the other component and bounds a singular
  disc missing it, can be neither inserted nor eliminated (`Kirby.not_isMove_claspLink`).
* Properties: a Kirby move changes the number of components by at most one, and it always
  changes the link as a subset of the sphere; between framed links with the same number of
  components it is a handle slide, otherwise an insertion or an elimination.
* Kirby equivalence: it is reflexive, symmetric and transitive, it contains isotopy of framed
  links and the Kirby moves, and it is the smallest such relation
  (`Kirby.equivalent_iff_forall`); two framed links are equivalent exactly when a finite chain of
  framed links joins them in which neighbours are isotopic or differ by one Kirby move, made in
  one direction or in the other (`Kirby.equivalent_iff_reflTransGen`).  The empty link is
  equivalent to every standard trivial link with framings `±1`.
* Undoing a slide: a handle slide is undone inside Kirby equivalence by the definition of an
  equivalence relation (`Kirby.equivalent_of_isHandleSlide_symm`).  For the Hopf slide over a
  circle with framing `0` the way back is also made of forward steps: an isotopy, a second slide
  and another isotopy (`Kirby.equivalent_hopfSlide_complexHopf`, which uses neither symmetry nor
  a move read backwards), so that the Hopf links with framings `0`, `a` and `0`, `a + 2` are
  equivalent (`Kirby.equivalent_complexHopf_add_two`).
* An invariant and non-examples of Kirby equivalence: the absolute value of the determinant of
  the linking matrix does not change under isotopy and under the Kirby moves; so the unknots
  with framings `p` and `q` are not equivalent unless `|p| = |q|`, and the unknot with framing
  `0` is not equivalent to the empty link.
* A finer invariant: the values of the linking form of the linking matrix `A`, the numbers
  `yᵀ A y` modulo `1` for the rational vectors `y` with `A y` integral, do not change under
  isotopy and under the Kirby moves either (`Kirby.equivalent_linkingFormValues_linkingMatrix`).
  So the unknots with framings `3` and `-3` are not equivalent, and neither are the unknot with
  framing `5` and the Hopf link with framings `2` and `3`, although the determinants agree.
-/

namespace Kirby

open scoped Manifold ContDiff
open Metric

variable {l m n : ℕ}

/-- The framed links with `n` components in the 3-sphere, the unit sphere of `ℝ⁴`. -/
abbrev SphereLink (n : ℕ) : Type :=
  Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n

/-! ### Kirby moves -/

/-- The insertion or the elimination of an unknotted component with framing `±1` that is unlinked
from the other components is a Kirby move. -/
theorem isMove_of_isStabilization
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsStabilization L L') : IsMove L L' :=
  Or.inl h

/-- A handle slide is a Kirby move. -/
theorem isMove_of_isHandleSlide
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsHandleSlide L L') : IsMove L L' :=
  Or.inr h

/-- A Kirby move keeps the number of components or changes it by one. -/
theorem isMove_card
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMove L L') : n = m ∨ n = m + 1 ∨ m = n + 1 := by
  rcases h with h | ⟨e, -⟩
  · exact Or.inr (isStabilization_card L L' h)
  · exact Or.inl (Fin.equiv_iff_eq.1 ⟨e⟩).symm

/-- Two framed links whose numbers of components differ by two or more are not related by a
Kirby move. -/
theorem not_isMove_add_two
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + n + 2)) :
    ¬ IsMove L L' ∧ ¬ IsMove L' L := by
  constructor <;> intro h <;> have := isMove_card h <;> omega

/-- Between framed links with the same number of components, a Kirby move is a handle slide. -/
theorem isMove_iff_isHandleSlide
    (L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsMove L L' ↔ IsHandleSlide L L' := by
  refine ⟨fun h => h.resolve_left fun h' => ?_, Or.inr⟩
  have := isStabilization_card L L' h'
  omega

/-- Between framed links with different numbers of components, a Kirby move is the insertion or
the elimination of an unknotted, unlinked component with framing `±1`. -/
theorem isMove_iff_isStabilization
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (hmn : m ≠ n) :
    IsMove L L' ↔ IsStabilization L L' := by
  refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rintro ⟨e, -⟩
  exact hmn (Fin.equiv_iff_eq.1 ⟨e⟩)

/-- The inverse of an insertion is an elimination, and both are Kirby moves: between framed links
with different numbers of components the relation is symmetric. -/
theorem isMove_comm_of_ne
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (hmn : m ≠ n) :
    IsMove L L' ↔ IsMove L' L := by
  rw [isMove_iff_isStabilization L L' hmn, isMove_iff_isStabilization L' L hmn.symm,
    isStabilization_comm]

/-- An insertion adds a point to the link: the inserted component does not meet the old link. -/
theorem exists_mem_carrier_of_isBlowUp {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Fact (Knot.IsSphereOrSpace (𝓡 3) M)]
    {L : Knot.IntFramedLink (𝓡 3) M m} {L' : Knot.IntFramedLink (𝓡 3) M n} (h : IsBlowUp L L') :
    ∃ x ∈ L'.toLink.carrier, x ∉ L.toLink.carrier := by
  obtain ⟨k, ι, hι, hsub, -⟩ := h
  refine ⟨L'.toLink k 0, Knot.Link.apply_mem_carrier _ k 0, fun hx => ?_⟩
  obtain ⟨i, t, hit⟩ := Knot.Link.mem_carrier.1 hx
  rw [← hsub] at hit
  have hk : ι i = k := (L'.toLink.injective (show L'.toLink (ι i) t = L'.toLink k 0 from hit)).1
  have hmem : ι i ∈ Set.range ι := ⟨i, rfl⟩
  rw [hι] at hmem
  exact hmem hk

/-- A handle slide adds a point to the link: the new component runs along a parallel of another
component, and this parallel does not meet the old link. -/
theorem exists_mem_carrier_of_isHandleSlide
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsHandleSlide L L') : ∃ x ∈ L'.toLink.carrier, x ∉ L.toLink.carrier := by
  obtain ⟨e, i, j, -, -, ε, T, b, -, -, -, ⟨⟨-, hinj, -, -, hon⟩, -, -, -, hK, -⟩, -⟩ := h
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
    ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hpar : b (1, 0) ∈ (T.parallel j).carrier := (hon _ h10).2 rfl
  have hedge : b (1, 0) ∉ b '' {p : ℝ × ℝ | p.1 = 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} := by
    rintro ⟨q, ⟨hq1, hq2⟩, hq⟩
    have hqmem : q ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
      ⟨⟨by rw [hq1]; exact zero_le_one, hq2.1.le⟩, ⟨hq1.le, hq2.2.le⟩⟩
    have hq0 : q.2 = 0 := congrArg Prod.snd (hinj hqmem h10 hq)
    rw [hq0] at hq2
    exact lt_irrefl _ hq2.1
  refine ⟨b (1, 0), ?_, fun hx => ?_⟩
  · have hx := hK ⟨hpar, hedge⟩
    rw [Knot.Link.carrier_component] at hx
    exact Set.mem_iUnion.2 ⟨e i, hx⟩
  · obtain ⟨k, t, hkt⟩ := Knot.Link.mem_carrier.1 hx
    obtain ⟨i', s, hs⟩ := Knot.Link.mem_carrier.1 hpar
    have hi' : i' = 0 := Subsingleton.elim _ _
    subst hi'
    refine Knot.Tube.parallel_ne T j k s (Knot.Link.flip (ε k) t) ?_
    rw [hs, ← hkt]
    show L.toLink k t = L.toLink k (Knot.Link.flip (ε k) (Knot.Link.flip (ε k) t))
    rw [Knot.Link.flip_flip]

/-- A Kirby move always changes the link as a subset of the sphere: an insertion or an
elimination by a whole component, a handle slide by the part of the new component that runs along
the parallel. -/
theorem isMove_carrier_ne
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMove L L') : L.toLink.carrier ≠ L'.toLink.carrier := by
  intro heq
  rcases h with (h | h) | h
  · obtain ⟨x, hx, hx'⟩ := exists_mem_carrier_of_isBlowUp h
    exact hx' (heq ▸ hx)
  · obtain ⟨x, hx, hx'⟩ := exists_mem_carrier_of_isBlowUp h
    exact hx' (heq ▸ hx)
  · obtain ⟨x, hx, hx'⟩ := exists_mem_carrier_of_isHandleSlide h
    exact hx' (heq ▸ hx)

/-- No framed link is related to itself by a Kirby move. -/
theorem not_isMove_self
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : ¬ IsMove L L :=
  fun h => isMove_carrier_ne h rfl

/-- Reversing the orientation of some components, relabelling the components and changing the
framings, without moving the link, is never a Kirby move. -/
theorem not_isMove_reindex_reorient
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (f : Fin n → ℤ) :
    ¬ IsMove L ⟨(L.toLink.reindex σ).reorient ε, f⟩ := fun h =>
  isMove_carrier_ne h (by simp)

/-! ### Insertions and eliminations in the standard trivial links -/

/-- In the 3-sphere: the standard trivial links with `n` and `n + 1` components, with framings
`f` and `g`, are related by a Kirby move exactly when the first `n` framings agree and the last
circle has framing `1` or `-1`. -/
theorem isMove_toSphere_unlink_iff (n : ℕ) (f : Fin n → ℤ) (g : Fin (n + 1) → ℤ) :
    IsMove (Knot.IntFramedLink.toSphere ⟨Knot.unlink n, f⟩)
        (Knot.IntFramedLink.toSphere ⟨Knot.unlink (n + 1), g⟩) ↔
      (∀ i : Fin n, g i.castSucc = f i) ∧ (g (Fin.last n) = 1 ∨ g (Fin.last n) = -1) := by
  constructor
  · intro h
    rw [isMove_iff_isStabilization _ _ (Nat.succ_ne_self n).symm] at h
    rcases h with h | h
    · obtain ⟨k, ι, hι, hsub, hfr, hk, -⟩ := h
      have hιi : ∀ i, ι i = i.castSucc := by
        intro i
        have h1 : Knot.stereoInv (Knot.unlink (n + 1) (ι i) 0) =
            Knot.stereoInv (Knot.unlink n i 0) :=
          congrFun (congrFun (congrArg Knot.Link.toFun hsub) i) 0
        exact Fin.ext (Knot.unlinkCurve_injective (Knot.stereoInv_injective h1)).1
      have hk' : k = Fin.last n := by
        by_contra hne
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hne
        have hmem : ι j ∈ Set.range ι := ⟨j, rfl⟩
        rw [hι, hιi] at hmem
        exact hmem rfl
      subst hk'
      exact ⟨fun i => by rw [← hιi]; exact hfr i, hk⟩
    · have := h.card_eq
      omega
  · intro h
    exact isMove_of_isStabilization
      (isStabilization_toSphere _ _ ((isStabilization_unlink_iff n f g).2 h))

/-- In the 3-sphere: the insertion of the standard unknot with framing `a` into the empty link is
a Kirby move exactly when `a` is `1` or `-1`. -/
theorem isMove_toSphere_empty_unknot_iff
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (a : ℤ) :
    IsMove L.toSphere (Knot.IntFramedLink.toSphere ⟨Knot.unknot, fun _ => a⟩) ↔
      a = 1 ∨ a = -1 := by
  have hu : Knot.unknot = Knot.unlink 1 := by
    refine Knot.Link.ext fun i t => ?_
    fin_cases i
    exact (congrFun Knot.unlinkCurve_zero t).symm
  have hL : L = ⟨Knot.unlink 0, L.framing⟩ := by
    obtain ⟨L, fr⟩ := L
    congr
    exact Knot.Link.ext fun i => i.elim0
  rw [hu, hL, isMove_toSphere_unlink_iff]
  simp

/-- In the 3-sphere: the elimination of the standard unknot with framing `a`, which leaves the
empty link, is a Kirby move exactly when `a` is `1` or `-1`. -/
theorem isMove_toSphere_unknot_empty_iff
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (a : ℤ) :
    IsMove (Knot.IntFramedLink.toSphere ⟨Knot.unknot, fun _ => a⟩) L.toSphere ↔
      a = 1 ∨ a = -1 := by
  rw [isMove_comm_of_ne _ _ one_ne_zero, isMove_toSphere_empty_unknot_iff]

/-- The unknot with framing `0` cannot be inserted into the empty link by a Kirby move. -/
theorem not_isMove_toSphere_empty_unknot_zero
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    ¬ IsMove L.toSphere (Knot.IntFramedLink.toSphere ⟨Knot.unknot, fun _ => 0⟩) := by
  rw [isMove_toSphere_empty_unknot_iff]
  norm_num

/-! ### A knotted circle is not inserted -/

/-- Between framed links of `ℝ³` with different numbers of components, seen in the 3-sphere, a
Kirby move is the insertion or the elimination of an unknotted, unlinked component with framing
`±1` in `ℝ³`: a disc in the sphere that passes through the point at infinity can be pushed off
it. -/
theorem isMove_toSphere_iff_isStabilization
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hmn : m ≠ n) :
    IsMove L.toSphere L'.toSphere ↔ IsStabilization L L' := by
  rw [isMove_iff_isStabilization _ _ hmn, isStabilization_toSphere_iff]

/-- The clause "unknotted" is needed.  A trefoil, whatever its framing, in particular with the
framing `1` or `-1`, is not related to the empty link by a Kirby move, in either direction: it
has linking number `0` with every other component, there being none, but it bounds no embedded
disc. -/
theorem not_isMove_toSphere_empty_leftTrefoil
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (f : Fin 1 → ℤ) :
    ¬ IsMove L.toSphere
        (⟨Knot.leftTrefoil, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1).toSphere ∧
      ¬ IsMove
        (⟨Knot.leftTrefoil, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1).toSphere
        L.toSphere := by
  rw [isMove_iff_isStabilization _ _ (by omega), isMove_iff_isStabilization _ _ (by omega),
    isStabilization_comm _ L.toSphere, and_self, isStabilization_toSphere_iff]
  exact not_isStabilization_leftTrefoil L f

/-! ### A linked circle is not inserted -/

/-- The clause "unlinked" is needed.  No Kirby move leads from a knot to the Hopf link of `ℝ³`
seen in the sphere, or from this Hopf link to a knot, whatever the knot and the framings: the two
circles have linking number `-1`, so neither of them bounds a disc that misses the other one,
although each of them is unknotted. -/
theorem not_isMove_toSphere_hopfLink
    (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (g : Fin 2 → ℤ) :
    ¬ IsMove K (Knot.IntFramedLink.toSphere ⟨Knot.hopfLink, g⟩) ∧
      ¬ IsMove (Knot.IntFramedLink.toSphere ⟨Knot.hopfLink, g⟩) K := by
  have key : ¬ IsBlowUp K (Knot.IntFramedLink.toSphere ⟨Knot.hopfLink, g⟩) := by
    rintro ⟨k, -, -, -, -, -, hk⟩
    have h0 := hk.sphereLinkingNumber_eq_zero (k + 1)
    have h1 : (Knot.IntFramedLink.toSphere ⟨Knot.hopfLink, g⟩).toLink.sphereLinkingNumber
        (k + 1) k = -1 := by
      show Knot.hopfLink.toSphere.sphereLinkingNumber (k + 1) k = -1
      rw [Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.linkingNumber_hopfLink (by omega)]
    omega
  have hcard : ¬ IsBlowUp (Knot.IntFramedLink.toSphere ⟨Knot.hopfLink, g⟩) K := fun h => by
    have := h.card_eq
    omega
  constructor
  · rw [isMove_iff_isStabilization _ _ (by decide)]
    rintro (h | h)
    exacts [key h, hcard h]
  · rw [isMove_iff_isStabilization _ _ (by decide)]
    rintro (h | h)
    exacts [hcard h, key h]

/-! ### A circle with linking number zero that is not split -/

/-- "Unlinked" means split from the other components, not linking number zero.  The clasp link
`Kirby.claspLink`, a link of the type of the Whitehead link, consists of a great circle and of a
curve that runs around it and hooks into itself.  All its linking numbers vanish, and the second
component bounds a smooth singular disc that misses the great circle.  Still, whatever the
framings, the second component can neither be inserted next to the great circle nor be
eliminated by a Kirby move: it bounds no embedded disc that misses the great circle. -/
theorem not_isMove_claspLink (f : Fin 1 → ℤ) (g : Fin 2 → ℤ) :
    (∀ i j, claspLink.sphereLinkingNumber i j = 0) ∧
      (∃ d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧
        (∀ t : ℝ, d (Complex.exp (t * Complex.I)) = claspLink 1 t) ∧
        ∀ t, claspLink 0 t ∉ d '' closedBall 0 1) ∧
      ¬ IsMove (⟨claspLink.component 0, f⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        ⟨claspLink, g⟩ ∧
      ¬ IsMove (⟨claspLink, g⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
        ⟨claspLink.component 0, f⟩ := by
  have key : ¬ IsBlowUp (⟨claspLink.component 0, f⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      ⟨claspLink, g⟩ := by
    rintro ⟨k, ι, hι, hsub, -, -, hk⟩
    have hk1 : k ≠ 1 := fun h => not_isSplitUnknot_claspLink_one (h ▸ hk)
    have h0 : claspLink (ι 0) 0 = claspLink 0 0 :=
      congrFun (congrFun (congrArg Knot.Link.toFun hsub) 0) 0
    have hι0 : ι 0 = 0 := (claspLink.injective h0).1
    have hmem : ι 0 ∈ Set.range ι := ⟨0, rfl⟩
    rw [hι, hι0] at hmem
    exact hmem (show (0 : Fin 2) = k by omega)
  have hcard : ¬ IsBlowUp (⟨claspLink, g⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨claspLink.component 0, f⟩ := fun h => by
    have := h.card_eq
    omega
  refine ⟨sphereLinkingNumber_claspLink, ⟨claspDisc, contMDiff_claspDisc,
    fun t => Subtype.ext (claspDiscFun_exp t), ?_⟩, ?_, ?_⟩
  · rintro t ⟨w, -, hw⟩
    exact claspDiscFun_ne_claspAxisCurve w t (congrArg Subtype.val hw)
  · rw [isMove_iff_isStabilization _ _ (by decide)]
    rintro (h | h)
    exacts [key h, hcard h]
  · rw [isMove_iff_isStabilization _ _ (by decide)]
    rintro (h | h)
    exacts [hcard h, key h]

/-! ### The slide of one circle of the Hopf link over the other -/

/-- Sliding the second circle of the complex Hopf link, with framing `a`, over the first circle,
with framing `k`, is a Kirby move; the circle that has slid carries the framing `a + k + 2`, the
two circles having linking number `1`. -/
theorem isMove_complexHopf_hopfSlide (a k : ℤ) :
    IsMove (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide k, ![k, a + k + 2]⟩ := by
  refine Or.inr ⟨Equiv.refl (Fin 2), 1, 0, by decide, ?_, fun _ => false, hopfTube' k, hopfBand k,
    sphereLinkingNumber_corePair_hopfTube' k,
    fun p _ l hl => hopfBand_notMem_range_of_ne k p l hl,
    fun _ hp => hopfBand_notMem_openTube k hp, isBandSum_hopfSlide k,
    hopfSlide_codirected_left k, hopfSlide_codirected_right k, ?_⟩
  · intro l hl
    have h0 : l = 0 := by omega
    subst h0
    exact ⟨hopfSlide_zero k, rfl⟩
  · simp [sphereLinkingNumber_complexHopf']

/-- The link after the Hopf slide is related to the complex Hopf link by a Kirby move only with
the framing `k` on the circle that is slid over and the framing `a + k + 2` or `a + k - 2` on the
circle that slides, the sign being that of the linking number for the orientations chosen. -/
theorem isMove_complexHopf_hopfSlide_framing (a k : ℤ) (g : Fin 2 → ℤ)
    (h : IsMove (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide k, g⟩) : g 0 = k ∧ (g 1 = a + k + 2 ∨ g 1 = a + k - 2) := by
  obtain ⟨x, hx, hx'⟩ := exists_mem_carrier_of_isHandleSlide
    ((isMove_iff_isHandleSlide _ _).1 (isMove_complexHopf_hopfSlide a k))
  have hx1 : x ∈ Set.range (hopfSlide k 1) := by
    obtain ⟨i, t, hit⟩ := Knot.Link.mem_carrier.1 hx
    fin_cases i
    · refine absurd ?_ hx'
      rw [← hit]
      show hopfSlide k 0 t ∈ _
      rw [hopfSlide_zero]
      exact Knot.Link.apply_mem_carrier _ 0 t
    · exact ⟨t, hit⟩
  have hne : ∀ l : Fin 2, (hopfSlide k 1 : ℝ → _) ≠ complexHopf l := by
    intro l hl
    rw [hl] at hx1
    obtain ⟨t, ht⟩ := hx1
    exact hx' (ht ▸ Knot.Link.apply_mem_carrier _ l t)
  obtain ⟨e, i, j, hij, hkeep, ε, T, b, -, -, -, -, -, -, hfr⟩ :=
    (isMove_iff_isHandleSlide _ _).1 h
  have hi : i = 1 := by
    by_contra hi
    have hi0 : i = 0 := by omega
    have h1 := (hkeep 1 (by omega)).1
    have he : e 1 = 1 ∨ e 1 = 0 := by omega
    rcases he with he | he
    · rw [he] at h1
      exact hne 1 h1
    · rw [he] at h1
      have h2 : complexHopf 0 0 = complexHopf 1 0 := by
        rw [← hopfSlide_zero k]
        exact congrFun h1 0
      exact absurd (complexHopf.injective h2).1 (by decide)
  subst hi
  have hj : j = 0 := by omega
  subst hj
  have h0 := hkeep 0 (by decide)
  have he0 : e 0 = 0 := by
    by_contra he
    have he1 : e 0 = 1 := by omega
    rw [he1] at h0
    exact hne 0 h0.1
  have he1 : e 1 = 1 := by
    by_contra he
    have he' : e 1 = 0 := by omega
    exact absurd (e.injective (he'.trans he0.symm)) (by decide)
  rw [he0] at h0
  rw [he1, Knot.Link.sphereLinkingNumber_reorient, sphereLinkingNumber_complexHopf'] at hfr
  refine ⟨h0.2, ?_⟩
  change g 1 = a + k + 2 * _ at hfr
  rcases h1 : ε 1 with _ | _ <;> rcases h0 : ε 0 with _ | _ <;> simp [h1, h0] at hfr <;> omega

/-- The Hopf slide with the framing `a + k` on the circle that slides, the linking number being
left out, is not a Kirby move. -/
theorem not_isMove_complexHopf_hopfSlide (a k : ℤ) :
    ¬ IsMove (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide k, ![k, a + k]⟩ := fun h => by
  have h2 := (isMove_complexHopf_hopfSlide_framing a k _ h).2
  have h3 : (![k, a + k] : Fin 2 → ℤ) 1 = a + k := rfl
  rw [h3] at h2
  omega

/-! ### Kirby equivalence -/

/-- Kirby equivalence is reflexive: the sequence of framed links may consist of one link. -/
theorem equivalent_refl
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Equivalent L L :=
  Relation.EqvGen.refl _

/-- Kirby equivalence is symmetric. -/
theorem equivalent_symm
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Equivalent L L') : Equivalent L' L :=
  Relation.EqvGen.symm _ _ h

/-- Kirby equivalence is transitive. -/
theorem equivalent_trans
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L'' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Equivalent L L') (h' : Equivalent L' L'') : Equivalent L L'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Isotopic framed links are Kirby equivalent. -/
theorem equivalent_of_isotopic
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB L') : Equivalent L L' :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- Framed links related by a Kirby move are Kirby equivalent. -/
theorem equivalent_of_isMove
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsMove L L') : Equivalent L L' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- A handle slide can be undone inside Kirby equivalence: the framed link after a handle slide
is Kirby equivalent to the framed link before it. -/
theorem equivalent_of_isHandleSlide_symm
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsHandleSlide L L') : Equivalent L' L :=
  equivalent_symm (equivalent_of_isMove (isMove_of_isHandleSlide h))

/-- Kirby equivalence is contained in every equivalence relation between framed links that
contains isotopy of framed links and the Kirby moves. -/
theorem equivalent_induction {R : ∀ m n : ℕ, SphereLink m → SphereLink n → Prop}
    (hrefl : ∀ n L, R n n L L)
    (hsymm : ∀ m n L L', R m n L L' → R n m L' L)
    (htrans : ∀ l m n L L' L'', R l m L L' → R m n L' L'' → R l n L L'')
    (hiso : ∀ m n L L', L.IsotopicB L' → R m n L L')
    (hmove : ∀ m n L L', IsMove L L' → R m n L L')
    {L : SphereLink m} {L' : SphereLink n} (h : Equivalent L L') : R m n L L' := by
  have key : ∀ a b : Σ k, Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k,
      Relation.EqvGen
        (fun a b : Σ k, Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k =>
          a.2.IsotopicB b.2 ∨ IsMove a.2 b.2) a b → R a.1 b.1 a.2 b.2 := by
    intro a b hab
    induction hab with
    | rel _ _ hstep => exact hstep.elim (hiso _ _ _ _) (hmove _ _ _ _)
    | refl _ => exact hrefl _ _
    | symm _ _ _ ih => exact hsymm _ _ _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact htrans _ _ _ _ _ _ ih₁ ih₂
  exact key ⟨m, L⟩ ⟨n, L'⟩ h

/-- Kirby equivalence is the smallest equivalence relation between framed links in the 3-sphere
that contains isotopy of framed links and the Kirby moves. -/
theorem equivalent_iff_forall (L : SphereLink m) (L' : SphereLink n) :
    Equivalent L L' ↔
      ∀ R : ∀ m n : ℕ, SphereLink m → SphereLink n → Prop,
        (∀ n L, R n n L L) → (∀ m n L L', R m n L L' → R n m L' L) →
        (∀ l m n L L' L'', R l m L L' → R m n L' L'' → R l n L L'') →
        (∀ m n L L', L.IsotopicB L' → R m n L L') → (∀ m n L L', IsMove L L' → R m n L L') →
        R m n L L' :=
  ⟨fun h _ hrefl hsymm htrans hiso hmove => equivalent_induction hrefl hsymm htrans hiso hmove h,
    fun h => h (fun _ _ L L' => Equivalent L L') (fun _ => equivalent_refl)
      (fun _ _ _ _ => equivalent_symm) (fun _ _ _ _ _ _ => equivalent_trans)
      (fun _ _ _ _ => equivalent_of_isotopic) (fun _ _ _ _ => equivalent_of_isMove)⟩

/-- Kirby equivalence by finite sequences.  Two framed links are Kirby equivalent if and only if
a finite chain of framed links joins them in which every link is isotopic to the next one, or the
next one arises from it by one Kirby move, or it arises from the next one by one Kirby move. -/
theorem equivalent_iff_reflTransGen (L : SphereLink m) (L' : SphereLink n) :
    Equivalent L L' ↔
      Relation.ReflTransGen
        (fun a b : Σ k, SphereLink k => a.2.IsotopicB b.2 ∨ IsMove a.2 b.2 ∨ IsMove b.2 a.2)
        ⟨m, L⟩ ⟨n, L'⟩ := by
  unfold Equivalent
  rw [← Relation.EqvGen.reflTransGen_symmGen]
  constructor
  · refine Relation.ReflTransGen.mono (fun a b h => ?_) _ _
    rcases h with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Knot.IntFramedLink.Sanity.isotopic_symm h)
    · exact Or.inr (Or.inr h)
  · refine Relation.ReflTransGen.mono (fun a b h => ?_) _ _
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-- A function of framed links that does not change under isotopy and under Kirby moves takes
the same value on Kirby equivalent framed links. -/
theorem equivalent_invariant {k : Type*}
    (τ : ∀ n : ℕ, Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → k)
    (hiso : ∀ m n L L', L.IsotopicB L' → τ m L = τ n L')
    (hmove : ∀ m n L L', IsMove L L' → τ m L = τ n L')
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Equivalent L L') : τ m L = τ n L' :=
  equivalent_induction (R := fun m n L L' => τ m L = τ n L') (fun _ _ => rfl)
    (fun _ _ _ _ h => h.symm) (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) hiso hmove h

/-- Two framed links on which some function invariant under isotopy and under Kirby moves takes
different values are not Kirby equivalent. -/
theorem not_equivalent_of_invariant_ne {k : Type*}
    (τ : ∀ n : ℕ, Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → k)
    (hiso : ∀ m n L L', L.IsotopicB L' → τ m L = τ n L')
    (hmove : ∀ m n L L', IsMove L L' → τ m L = τ n L')
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : τ m L ≠ τ n L') : ¬ Equivalent L L' :=
  fun h' => h (equivalent_invariant τ hiso hmove h')

/-- The empty link is Kirby equivalent to every standard trivial link all of whose framings are
`1` or `-1`: the circles are inserted one after the other. -/
theorem equivalent_toSphere_empty_unlink
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (n : ℕ) (f : Fin n → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) :
    Equivalent L.toSphere (Knot.IntFramedLink.toSphere ⟨Knot.unlink n, f⟩) := by
  induction n with
  | zero =>
    rw [Knot.IntFramedLink.Sanity.eq_of_zero L ⟨Knot.unlink 0, f⟩]
    exact equivalent_refl _
  | succ n ih =>
    exact equivalent_trans (ih (fun i => f i.castSucc) fun i => hf _)
      (equivalent_of_isMove
        ((isMove_toSphere_unlink_iff n _ f).2 ⟨fun _ => rfl, hf _⟩))

/-- Every standard trivial link all of whose framings are `1` or `-1` is Kirby equivalent to the
empty link: the circles are eliminated one after the other. -/
theorem equivalent_toSphere_unlink_empty
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (n : ℕ) (f : Fin n → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) :
    Equivalent (Knot.IntFramedLink.toSphere ⟨Knot.unlink n, f⟩) L.toSphere := by
  induction n with
  | zero =>
    rw [Knot.IntFramedLink.Sanity.eq_of_zero L ⟨Knot.unlink 0, f⟩]
    exact equivalent_refl _
  | succ n ih =>
    refine equivalent_trans (equivalent_of_isMove ?_) (ih (fun i => f i.castSucc) fun i => hf _)
    rw [isMove_comm_of_ne _ _ (Nat.succ_ne_self n)]
    exact (isMove_toSphere_unlink_iff n _ f).2 ⟨fun _ => rfl, hf _⟩

/-- Two standard trivial links with framings `±1` are Kirby equivalent, whatever their numbers of
components. -/
theorem equivalent_toSphere_unlink_unlink (m n : ℕ) (f : Fin m → ℤ) (g : Fin n → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hg : ∀ i, g i = 1 ∨ g i = -1) :
    Equivalent (Knot.IntFramedLink.toSphere ⟨Knot.unlink m, f⟩)
      (Knot.IntFramedLink.toSphere ⟨Knot.unlink n, g⟩) :=
  equivalent_trans (equivalent_toSphere_unlink_empty ⟨Knot.unlink 0, Fin.elim0⟩ m f hf)
    (equivalent_toSphere_empty_unlink ⟨Knot.unlink 0, Fin.elim0⟩ n g hg)

/-- Kirby equivalence is coarser than isotopy: the unknots with framings `1` and `-1` are Kirby
equivalent, and they are not isotopic as framed links. -/
theorem equivalent_toSphere_unknot_one_neg_one :
    Equivalent (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ => 1⟩)
        (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ => -1⟩) ∧
      ¬ (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ => 1⟩).IsotopicB
        (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ => -1⟩) := by
  refine ⟨equivalent_toSphere_unlink_unlink 1 1 _ _ (fun _ => Or.inl rfl) fun _ => Or.inr rfl,
    fun h => ?_⟩
  have h' := Knot.IntFramedLink.Sanity.sum_framing_eq_of_isotopic h
  simp [Knot.IntFramedLink.toSphere] at h'

/-- The complex Hopf link with framings `k` and `a` is Kirby equivalent to the link obtained by
sliding its second circle over the first one, with framings `k` and `a + k + 2`; the orientations
of the circles before the slide do not matter. -/
theorem equivalent_complexHopf_hopfSlide (a k : ℤ) (ε : Fin 2 → Bool) :
    Equivalent (⟨complexHopf.reorient ε, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide k, ![k, a + k + 2]⟩ :=
  equivalent_trans
    (equivalent_of_isotopic (Knot.IntFramedLink.Sanity.isotopic_symm
      (Knot.IntFramedLink.Sanity.isotopic_reorient ⟨complexHopf, ![k, a]⟩ ε)))
    (equivalent_of_isMove (isMove_complexHopf_hopfSlide a k))

/-- A framed link reached from another one by isotopies and Kirby moves, all made forwards, is
Kirby equivalent to it. -/
theorem equivalent_of_reflTransGen {L : SphereLink m} {L' : SphereLink n}
    (h : Relation.ReflTransGen
      (fun a b : Σ k, SphereLink k => a.2.IsotopicB b.2 ∨ IsMove a.2 b.2) ⟨m, L⟩ ⟨n, L'⟩) :
    Equivalent L L' :=
  Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ h

/-- The Hopf slide over a circle with framing `0` is undone by forward steps.  The link after the
slide, with the framings `0` and `a + 2`, is isotopic to the Hopf link with these framings; a
second slide, along the mirror image of the band, takes the framing `a + 2` back to `a`; and the
link after it is again isotopic to the Hopf link.  No move is read backwards. -/
theorem reflTransGen_hopfSlide_complexHopf (a : ℤ) :
    Relation.ReflTransGen
      (fun a b : Σ k, SphereLink k => a.2.IsotopicB b.2 ∨ IsMove a.2 b.2)
      ⟨2, ⟨hopfSlide 0, ![0, a + 2]⟩⟩ ⟨2, ⟨complexHopf, ![0, a]⟩⟩ := by
  have h1 : (⟨hopfSlide 0, ![0, a + 2]⟩ : SphereLink 2).IsotopicB
      (⟨complexHopf, ![0, a + 2]⟩ : SphereLink 2) :=
    Knot.IntFramedLink.Sanity.isotopic_of_isotopic isotopic_hopfSlide_zero rfl
  have h2 : IsMove (⟨complexHopf, ![0, a + 2]⟩ : SphereLink 2)
      (⟨hopfSlideMirror, ![0, a]⟩ : SphereLink 2) := by
    have h := isHandleSlideAt_hopfSlideMirror (a + 2)
    rw [add_sub_cancel_right] at h
    exact Or.inr ⟨_, _, _, h⟩
  have h3 : (⟨hopfSlideMirror, ![0, a]⟩ : SphereLink 2).IsotopicB
      (⟨complexHopf, ![0, a]⟩ : SphereLink 2) :=
    Knot.IntFramedLink.Sanity.isotopic_trans
      (Knot.IntFramedLink.Sanity.isotopic_of_isotopic
        (L' := ⟨complexHopf.reorient ![false, true], ![0, a]⟩) isotopic_hopfSlideMirror rfl)
      (Knot.IntFramedLink.Sanity.isotopic_symm
        (Knot.IntFramedLink.Sanity.isotopic_reorient ⟨complexHopf, ![0, a]⟩ ![false, true]))
  have s1 : Relation.ReflTransGen
      (fun a b : Σ k, SphereLink k => a.2.IsotopicB b.2 ∨ IsMove a.2 b.2)
      ⟨2, ⟨hopfSlide 0, ![0, a + 2]⟩⟩ ⟨2, ⟨complexHopf, ![0, a + 2]⟩⟩ :=
    Relation.ReflTransGen.single (Or.inl h1)
  have s2 : Relation.ReflTransGen
      (fun a b : Σ k, SphereLink k => a.2.IsotopicB b.2 ∨ IsMove a.2 b.2)
      ⟨2, ⟨hopfSlide 0, ![0, a + 2]⟩⟩ ⟨2, ⟨hopfSlideMirror, ![0, a]⟩⟩ :=
    s1.tail (Or.inr h2)
  exact s2.tail (Or.inl h3)

/-- The link after the Hopf slide over a circle with framing `0`, with the framings `0` and
`a + 2`, is Kirby equivalent to the Hopf link with the framings `0` and `a`. -/
theorem equivalent_hopfSlide_complexHopf (a : ℤ) :
    Equivalent (⟨hopfSlide 0, ![0, a + 2]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨complexHopf, ![0, a]⟩ :=
  equivalent_of_reflTransGen (reflTransGen_hopfSlide_complexHopf a)

/-- The framing of the second circle of the complex Hopf link whose first circle has the framing
`0` can be raised by `2` by isotopies and Kirby moves made forwards, and it can be lowered by `2`
in the same way. -/
theorem reflTransGen_complexHopf_add_two (a : ℤ) :
    Relation.ReflTransGen
        (fun a b : Σ k, SphereLink k => a.2.IsotopicB b.2 ∨ IsMove a.2 b.2)
        ⟨2, ⟨complexHopf, ![0, a]⟩⟩ ⟨2, ⟨complexHopf, ![0, a + 2]⟩⟩ ∧
      Relation.ReflTransGen
        (fun a b : Σ k, SphereLink k => a.2.IsotopicB b.2 ∨ IsMove a.2 b.2)
        ⟨2, ⟨complexHopf, ![0, a + 2]⟩⟩ ⟨2, ⟨complexHopf, ![0, a]⟩⟩ := by
  have hiso : (⟨hopfSlide 0, ![0, a + 2]⟩ : SphereLink 2).IsotopicB
      (⟨complexHopf, ![0, a + 2]⟩ : SphereLink 2) :=
    Knot.IntFramedLink.Sanity.isotopic_of_isotopic isotopic_hopfSlide_zero rfl
  have hiso' : (⟨complexHopf, ![0, a + 2]⟩ : SphereLink 2).IsotopicB
      (⟨hopfSlide 0, ![0, a + 2]⟩ : SphereLink 2) :=
    Knot.IntFramedLink.Sanity.isotopic_of_isotopic isotopic_hopfSlide_zero.symm rfl
  have hmove : IsMove (⟨complexHopf, ![0, a]⟩ : SphereLink 2)
      (⟨hopfSlide 0, ![0, a + 2]⟩ : SphereLink 2) := by
    have h := isMove_complexHopf_hopfSlide a 0
    rwa [add_zero] at h
  have s1 : Relation.ReflTransGen
      (fun a b : Σ k, SphereLink k => a.2.IsotopicB b.2 ∨ IsMove a.2 b.2)
      ⟨2, ⟨complexHopf, ![0, a]⟩⟩ ⟨2, ⟨hopfSlide 0, ![0, a + 2]⟩⟩ :=
    Relation.ReflTransGen.single (Or.inr hmove)
  have s2 : Relation.ReflTransGen
      (fun a b : Σ k, SphereLink k => a.2.IsotopicB b.2 ∨ IsMove a.2 b.2)
      ⟨2, ⟨complexHopf, ![0, a + 2]⟩⟩ ⟨2, ⟨hopfSlide 0, ![0, a + 2]⟩⟩ :=
    Relation.ReflTransGen.single (Or.inl hiso')
  exact ⟨s1.tail (Or.inl hiso), s2.trans (reflTransGen_hopfSlide_complexHopf a)⟩

/-- The Hopf links with the framings `0`, `a` and `0`, `a + 2` are Kirby equivalent. -/
theorem equivalent_complexHopf_add_two (a : ℤ) :
    Equivalent (⟨complexHopf, ![0, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨complexHopf, ![0, a + 2]⟩ :=
  equivalent_of_reflTransGen (reflTransGen_complexHopf_add_two a).1

/-! ### The determinant of the linking matrix -/

/-- A Kirby move keeps the absolute value of the determinant of the linking matrix. -/
theorem isMove_natAbs_det_linkingMatrix
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsMove L L') :
    (L'.toLink.linkingMatrix L'.framing).det.natAbs =
      (L.toLink.linkingMatrix L.framing).det.natAbs := by
  rcases h with h | h
  · exact isStabilization_natAbs_det_linkingMatrix L L' h
  · rw [h.det_linkingMatrix_eq]

/-- The absolute value of the determinant of the linking matrix is an invariant of Kirby
equivalence: it is the order of the first homology group of the manifold obtained by surgery
(zero if the group is infinite). -/
theorem equivalent_natAbs_det_linkingMatrix
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Equivalent L L') :
    (L'.toLink.linkingMatrix L'.framing).det.natAbs =
      (L.toLink.linkingMatrix L.framing).det.natAbs :=
  (equivalent_invariant (fun _ L => (L.toLink.linkingMatrix L.framing).det.natAbs)
    (fun _ _ _ _ h => h.natAbs_det_linkingMatrix_eq.symm)
    (fun _ _ L L' h => (isMove_natAbs_det_linkingMatrix L L' h).symm) h).symm

/-- The unknots with framings `p` and `q` are not Kirby equivalent unless `|p| = |q|`: surgery
gives lens spaces with first homology groups of orders `|p|` and `|q|`. -/
theorem not_equivalent_toSphere_unknot (p q : ℤ) (h : p.natAbs ≠ q.natAbs) :
    ¬ Equivalent (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ => p⟩)
      (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ => q⟩) := by
  intro he
  have h' := equivalent_natAbs_det_linkingMatrix _ _ he
  rw [Matrix.det_unique, Matrix.det_unique, Knot.Link.linkingMatrix_apply_self,
    Knot.Link.linkingMatrix_apply_self] at h'
  exact h h'.symm

/-- The unknot with framing `0` is not Kirby equivalent to the empty link: surgery gives
`S¹ × S²` and the 3-sphere. -/
theorem not_equivalent_toSphere_unknot_zero_empty
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    ¬ Equivalent (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ => 0⟩) L := by
  intro he
  have h' := equivalent_natAbs_det_linkingMatrix _ _ he
  rw [Matrix.det_fin_zero, Matrix.det_unique, Knot.Link.linkingMatrix_apply_self] at h'
  exact absurd h' (by decide)

/-- **The unknot with framing `1` or `-1` is Kirby equivalent to the empty link**: one blow-down, the
elimination of its only component, leads from the one to the other.  With any other framing the
unknot is not Kirby equivalent to the empty link. -/
theorem equivalent_toSphere_unknot_empty_iff
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (a : ℤ) :
    Equivalent (Knot.IntFramedLink.toSphere ⟨Knot.unknot, fun _ => a⟩) L.toSphere ↔
      a = 1 ∨ a = -1 := by
  refine ⟨fun h => ?_, fun h => equivalent_of_isMove ((isMove_toSphere_unknot_empty_iff L a).2 h)⟩
  have h' := equivalent_natAbs_det_linkingMatrix _ _ h
  rw [Matrix.det_fin_zero, Matrix.det_unique, Knot.Link.linkingMatrix_apply_self] at h'
  exact Int.natAbs_eq_iff.1 h'.symm

/-! ### The values of the linking form -/

/-- A Kirby move keeps the values of the linking form of the linking matrix. -/
theorem isMove_linkingFormValues_linkingMatrix
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsMove L L') :
    (L'.toLink.linkingMatrix L'.framing).linkingFormValues =
      (L.toLink.linkingMatrix L.framing).linkingFormValues := by
  rcases h with h | h
  · exact isStabilization_linkingFormValues_linkingMatrix L L' h
  · exact h.linkingFormValues_eq

/-- The values of the linking form of the linking matrix `A`, the numbers `yᵀ A y` modulo `1` for
the rational vectors `y` with `A y` integral (`Matrix.linkingFormValues`), are an invariant of
Kirby equivalence: up to the sign convention, they are the values of the linking form of the
manifold obtained by surgery. -/
theorem equivalent_linkingFormValues_linkingMatrix
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Equivalent L L') :
    (L'.toLink.linkingMatrix L'.framing).linkingFormValues =
      (L.toLink.linkingMatrix L.framing).linkingFormValues :=
  (equivalent_invariant (fun _ L => (L.toLink.linkingMatrix L.framing).linkingFormValues)
    (fun _ _ _ _ h => h.linkingFormValues_linkingMatrix_eq.symm)
    (fun _ _ L L' h => (isMove_linkingFormValues_linkingMatrix L L' h).symm) h).symm

/-- The values of the linking form of the unknot with framing `p`: the numbers `p y²` modulo `1`
for the rational numbers `y` with `p y` an integer, that is the classes of `c² / p` for `p ≠ 0`. -/
theorem mem_linkingFormValues_toSphere_unknot (p : ℤ) (r : ℚ) :
    r ∈ ((Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ => p⟩).toLink.linkingMatrix
        (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ => p⟩).framing).linkingFormValues ↔
      ∃ (y : ℚ) (c k : ℤ), p * y = c ∧ p * y * y = r + k := by
  have hA : ∀ y : Fin 1 → ℚ, (((Knot.IntFramedLink.toSphere
      ⟨Knot.unlink 1, fun _ => p⟩).toLink.linkingMatrix (Knot.IntFramedLink.toSphere
      ⟨Knot.unlink 1, fun _ => p⟩).framing).map (Int.cast : ℤ → ℚ)).mulVec y =
        fun _ => p * y 0 := by
    intro y
    funext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply, Fin.fin_one_eq_zero i,
      Knot.Link.linkingMatrix_apply_self]
    rfl
  rw [Matrix.mem_linkingFormValues]
  constructor
  · rintro ⟨y, hy, k, hk⟩
    obtain ⟨c, hc⟩ := hy 0
    rw [hA] at hc hk
    refine ⟨y 0, c, k, hc, ?_⟩
    rw [← hk, dotProduct, Fin.sum_univ_one]
    ring
  · rintro ⟨y, c, k, hc, hk⟩
    refine ⟨fun _ => y, fun i => ⟨c, ?_⟩, k, ?_⟩
    · rw [hA]
      exact hc
    · rw [hA, dotProduct, Fin.sum_univ_one, ← hk]
      ring

/-- The Kirby calculus sees the orientation.  The unknots with framings `3` and `-3` are not
Kirby equivalent, although the determinants of their linking matrices agree up to sign: surgery
gives the lens space `L(3, 1)` with its two orientations, and the number `1/3` is a value of the
linking form for the framing `3` and not for the framing `-3`. -/
theorem not_equivalent_toSphere_unknot_three_neg_three :
    ¬ Equivalent (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ => 3⟩)
      (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ => -3⟩) := by
  intro he
  have h := equivalent_linkingFormValues_linkingMatrix _ _ he
  have h1 : (1 / 3 : ℚ) ∈ ((Knot.IntFramedLink.toSphere
      ⟨Knot.unlink 1, fun _ => 3⟩).toLink.linkingMatrix (Knot.IntFramedLink.toSphere
      ⟨Knot.unlink 1, fun _ => 3⟩).framing).linkingFormValues :=
    (mem_linkingFormValues_toSphere_unknot 3 _).2 ⟨1 / 3, 1, 0, by norm_num, by norm_num⟩
  rw [← h, mem_linkingFormValues_toSphere_unknot] at h1
  obtain ⟨y, c, k, hc, hk⟩ := h1
  have hy : y = -(c : ℚ) / 3 := by
    push_cast at hc
    linarith
  have hck : (c : ℚ) * c = -1 - 3 * k := by
    rw [hy] at hk
    push_cast at hk
    linarith
  have hck' : c * c = -1 - 3 * k := by exact_mod_cast hck
  have h3 : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  have h4 : c * c % 3 = 0 ∨ c * c % 3 = 1 := by
    rcases h3 with h3 | h3 | h3 <;> simp [Int.mul_emod, h3]
  omega

/-- The Kirby calculus sees more than the determinant of the linking matrix.  The unknot with
framing `5` and the complex Hopf link with framings `2` and `3` are not Kirby equivalent, although
both linking matrices have determinant `5`: surgery gives the lens spaces `L(5, 1)` and `L(5, 2)`,
and the number `3/5` is a value of the linking form for the Hopf link and not for the unknot. -/
theorem not_equivalent_toSphere_unknot_five_complexHopf :
    ¬ Equivalent (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ => 5⟩)
      (⟨complexHopf, ![2, 3]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) := by
  intro he
  have h := equivalent_linkingFormValues_linkingMatrix _ _ he
  have h1 : (3 / 5 : ℚ) ∈ ((⟨complexHopf, ![2, 3]⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2).toLink.linkingMatrix
      (![2, 3] : Fin 2 → ℤ)).linkingFormValues := by
    have hA : ∀ y : Fin 2 → ℚ, ((complexHopf.linkingMatrix (![2, 3] : Fin 2 → ℤ)).map
        (Int.cast : ℤ → ℚ)).mulVec y = ![2 * y 0 + y 1, y 0 + 3 * y 1] := by
      intro y
      have h01 : complexHopf.linkingMatrix (![2, 3] : Fin 2 → ℤ) 0 1 = 1 := by
        rw [Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide), sphereLinkingNumber_complexHopf]
      have h10 : complexHopf.linkingMatrix (![2, 3] : Fin 2 → ℤ) 1 0 = 1 := by
        rw [Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide), sphereLinkingNumber_complexHopf']
      funext i
      revert i
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]
    refine ⟨![3 / 5, -1 / 5], fun i => ?_, 0, ?_⟩
    · rw [hA]
      fin_cases i
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    · rw [hA]
      simp [dotProduct, Fin.sum_univ_two]
      norm_num
  rw [h, mem_linkingFormValues_toSphere_unknot] at h1
  obtain ⟨y, c, k, hc, hk⟩ := h1
  have hy : y = (c : ℚ) / 5 := by
    push_cast at hc
    linarith
  have hck : (c : ℚ) * c = 3 + 5 * k := by
    rw [hy] at hk
    push_cast at hk
    linarith
  have hck' : c * c = 3 + 5 * k := by exact_mod_cast hck
  have h5 : c % 5 = 0 ∨ c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
  have h6 : c * c % 5 = 0 ∨ c * c % 5 = 1 ∨ c * c % 5 = 4 := by
    rcases h5 with h5 | h5 | h5 | h5 | h5 <;> simp [Int.mul_emod, h5]
  omega

end Kirby
