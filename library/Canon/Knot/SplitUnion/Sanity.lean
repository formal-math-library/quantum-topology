/-
Tests of `Knot.Link.IsSplitUnion`: any two links have a split union; the trivial link with
`m + n` components is a split union of the trivial links with `m` and with `n` components, and
the Hopf link with a distant circle is a split union of the Hopf link and the unknot; the parts of
a split union are determined up to isotopy, have linking numbers zero with each other, and make
the union a split link; the Hopf link is not a split union of two knots, and the trivial link
with two components is not a split union of the unknot and a trefoil; the relation passes to
isotopic links, is symmetric up to renumbering, and gives back isotopy when one of the two links
is empty; two split unions of the same two links are isotopic, so that the split unions of two
links are the links isotopic to one of them, and those of two unknots are the links isotopic to
the trivial link with two components.
-/
import Canon.Knot.SplitUnion
import Canon.Knot.LinkingNumber.Sanity
import Canon.Knot.SplitLink.Sanity
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SplitUnionUnique
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Knot.UnlinkBalls

namespace Knot.SplitUnionSanity

open scoped Manifold

variable {m n : ℕ}

/-! ### Existence and examples -/

/-- A link whose first `m` components lie in a closed ball and whose last `n` components lie in
a disjoint closed ball is a split union of the two sublinks. -/
theorem isSplitUnion_sublink
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n))
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ)
    (hd : Disjoint (Metric.closedBall p₁ r₁) (Metric.closedBall p₂ r₂))
    (h₁ : ∀ i t, L (Fin.castAdd n i) t ∈ Metric.closedBall p₁ r₁)
    (h₂ : ∀ j t, L (Fin.natAdd m j) t ∈ Metric.closedBall p₂ r₂) :
    (L.sublink (Fin.castAddEmb n)).IsSplitUnion (L.sublink (Fin.natAddEmb m)) L :=
  ⟨L, p₁, p₂, r₁, r₂, Link.IsotopicB.refl L, hd, ⟨Link.IsotopicB.refl _, h₁⟩,
    Link.IsotopicB.refl _, h₂⟩

/-- Existence.  Any two links of `ℝ³` have a split union: a copy of the first in the unit ball
about the origin together with a copy of the second in the unit ball about `(3, 0, 0)`. -/
theorem exists_isSplitUnion
    (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n),
      L₁.IsSplitUnion L₂ L := by
  obtain ⟨K₁, hK₁, hb₁⟩ := L₁.exists_isotopic_forall_mem_closedBall 0 one_pos
  obtain ⟨K₂, hK₂, hb₂⟩ := L₂.exists_isotopic_forall_mem_closedBall !₂[(3 : ℝ), 0, 0] one_pos
  have hd : Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (Metric.closedBall (!₂[(3 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) 1) := by
    apply Metric.closedBall_disjoint_closedBall
    refine lt_dist_of_sq_lt ?_
    simp
    norm_num
  have hne : ∀ i j s t, K₁ i s ≠ K₂ j t := fun i j s t h =>
    Set.disjoint_left.1 hd (hb₁ i s) (h ▸ hb₂ j t)
  refine ⟨K₁.append K₂ hne, K₁.append K₂ hne, 0, !₂[(3 : ℝ), 0, 0], 1, 1,
    Link.IsotopicB.refl _, hd, ⟨?_, fun i t => ?_⟩, ?_, fun j t => ?_⟩
  · rw [Link.sublink_castAddEmb_append]
    exact hK₁.symm
  · rw [Link.append_castAdd]
    exact hb₁ i t
  · rw [Link.sublink_natAddEmb_append]
    exact hK₂.symm
  · rw [Link.append_natAdd]
    exact hb₂ j t

/-- Example of the source.  Every link `L` has a split union `L ⊔ O` with the unknot: the link
with a distant trivial circle added. -/
theorem exists_isSplitUnion_unknot
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + 1),
      L.IsSplitUnion unknot L' :=
  exists_isSplitUnion L unknot

/-- Example.  The trivial link with `m + n` components is a split union of the trivial links
with `m` and with `n` components. -/
theorem isSplitUnion_unlink (m n : ℕ) : (unlink m).IsSplitUnion (unlink n) (unlink (m + n)) :=
  ⟨unlink (m + n), 0, !₂[3 * ((m : ℝ) + n), 0, 0], 3 * (m : ℝ) - 2, 3 * (n : ℝ) + 1,
    Link.IsotopicB.refl _, disjoint_closedBall_unlink m n,
    ⟨Link.IsotopicB.of_eq (unlink_sublink_castAddEmb m n), unlink_castAdd_mem_closedBall m n⟩,
    unlink_sublink_natAddEmb_isotopic m n, unlink_natAdd_mem_closedBall m n⟩

/-- Example.  The trivial link with two components is a split union of two unknots. -/
theorem isSplitUnion_unknot_unknot : unknot.IsSplitUnion unknot (unlink (1 + 1)) := by
  have h := isSplitUnion_unlink 1 1
  rwa [unlink_one_eq_unknot] at h

/-- Example.  The Hopf link with a distant circle is a split union of the Hopf link and the
unknot. -/
theorem isSplitUnion_hopfWithCircle : hopfLink.IsSplitUnion unknot hopfWithCircle :=
  ⟨hopfWithCircle, 0, !₂[(10 : ℝ), 0, 0], 3, 2, Link.IsotopicB.refl _,
    disjoint_closedBall_hopfWithCircle,
    ⟨Link.IsotopicB.of_eq hopfWithCircle_sublink_castAddEmb,
      hopfWithCircle_castAdd_mem_closedBall⟩,
    hopfWithCircle_sublink_natAddEmb_isotopic, hopfWithCircle_natAdd_mem_closedBall⟩

/-! ### The two parts of a split union -/

/-- The parts are determined.  In a split union of `L₁` and `L₂` the first `m` components form a
link isotopic to `L₁` and the last `n` components form a link isotopic to `L₂`. -/
theorem isotopic_sublink_of_isSplitUnion
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n)}
    (h : L₁.IsSplitUnion L₂ L) :
    (L.sublink (Fin.castAddEmb n)).IsotopicB L₁ ∧ (L.sublink (Fin.natAddEmb m)).IsotopicB L₂ := by
  obtain ⟨L', p₁, p₂, r₁, r₂, hiso, -, ⟨ha, -⟩, hb, -⟩ := h
  exact ⟨(hiso.sublink _).trans ha, (hiso.sublink _).trans hb⟩

/-- Property.  In a split union every component of the first link has linking number `0` with
every component of the second: inside its ball it shrinks to the centre without meeting the
other ball. -/
theorem linkingNumber_eq_zero_of_isSplitUnion
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n)}
    (h : L₁.IsSplitUnion L₂ L) (i : Fin m) (j : Fin n) :
    L.linkingNumber (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by
  obtain ⟨L', p₁, p₂, r₁, r₂, hiso, hd, ⟨-, h₁⟩, -, h₂⟩ := h
  rw [hiso.linkingNumber_eq]
  have hr₁ : 0 ≤ r₁ := le_trans dist_nonneg (Metric.mem_closedBall.1 (h₁ i 0))
  refine LinkingNumberSanity.linkingNumber_eq_zero_of_shrinks L'
    (H := fun u s => (1 - u) • L' (Fin.castAdd n i) s + u • p₁) ?_ (fun u s => ?_) ?_
    (fun s => ?_) (fun u hu s t he => ?_)
  · have hL : ContDiff ℝ 2 fun p : ℝ × ℝ => L' (Fin.castAdd n i) p.2 :=
      ((L'.contDiff _).of_le ENat.LEInfty.out).comp contDiff_snd
    exact ((contDiff_const.sub contDiff_fst).smul hL).add (contDiff_fst.smul contDiff_const)
  · simp only [L'.periodic _ s]
  · funext s
    simp
  · simp
  · have hmem : (1 - u) • L' (Fin.castAdd n i) s + u • p₁ ∈ Metric.closedBall p₁ r₁ :=
      (convex_closedBall p₁ r₁) (h₁ i s) (Metric.mem_closedBall_self hr₁) (by linarith [hu.2])
        hu.1 (by ring)
    exact Set.disjoint_left.1 hd hmem (he ▸ h₂ j t)

/-- The link with split links.  A split union of two links that both have components is a split
link: a sphere about the centre of the first ball has the first link inside and the second
outside. -/
theorem isSplitLink_of_isSplitUnion
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n)}
    (h : L₁.IsSplitUnion L₂ L) (hm : 0 < m) (hn : 0 < n) : L.IsSplitLink := by
  obtain ⟨L', p₁, p₂, r₁, r₂, hiso, hd, ⟨-, h₁⟩, -, h₂⟩ := h
  have hr₁ : 0 ≤ r₁ := le_trans dist_nonneg (Metric.mem_closedBall.1 (h₁ ⟨0, hm⟩ 0))
  have hr₂ : 0 ≤ r₂ := le_trans dist_nonneg (Metric.mem_closedBall.1 (h₂ ⟨0, hn⟩ 0))
  obtain ⟨r, hin, hout⟩ := Link.exists_forall_dist_lt_of_disjoint_closedBall hd hr₁ hr₂
  refine ⟨L', p₁, r, Set.range (Fin.castAdd n), hiso, ⟨_, ⟨⟨0, hm⟩, rfl⟩⟩,
    ⟨Fin.natAdd m ⟨0, hn⟩, ?_⟩, ?_, fun k => ?_⟩
  · rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp at this
    omega
  · rintro _ ⟨i, rfl⟩ t
    exact hin _ (h₁ i t)
  · refine Fin.addCases (fun i hk => ?_) (fun j _ t => ?_) k
    · exact absurd ⟨i, rfl⟩ hk
    · exact hout _ (h₂ j t)

/-! ### Non-examples -/

/-- Non-example.  The Hopf link is not a split union of two knots. -/
theorem not_isSplitUnion_hopfLink
    (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ K₁.IsSplitUnion K₂ hopfLink := fun h =>
  SplitLinkSanity.not_isSplitLink_hopfLink (isSplitLink_of_isSplitUnion h one_pos one_pos)

/-- Non-example.  The trivial link with two components is not a split union of the unknot and
the left-handed trefoil: its second component is not a trefoil. -/
theorem not_isSplitUnion_unknot_leftTrefoil :
    ¬ unknot.IsSplitUnion leftTrefoil (unlink (1 + 1)) := fun h =>
  not_isotopic_leftTrefoil_unknot
    (((isotopic_sublink_of_isSplitUnion h).2.symm.trans
      (unlink_sublink_natAddEmb_isotopic 1 1)).trans (Link.IsotopicB.of_eq unlink_one_eq_unknot))

/-! ### Isotopy, numbering, and the empty link -/

/-- Property.  The relation depends only on the isotopy classes of the three links. -/
theorem isSplitUnion_iff_of_isotopic
    {L₁ L₁' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₂ L₂' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n)}
    (h₁ : L₁.IsotopicB L₁') (h₂ : L₂.IsotopicB L₂') (h : L.IsotopicB K) :
    L₁.IsSplitUnion L₂ L ↔ L₁'.IsSplitUnion L₂' K := by
  constructor
  · rintro ⟨L', p₁, p₂, r₁, r₂, hiso, hd, ⟨ha, hb⟩, hc, he⟩
    exact ⟨L', p₁, p₂, r₁, r₂, h.symm.trans hiso, hd, ⟨ha.trans h₁, hb⟩, hc.trans h₂, he⟩
  · rintro ⟨L', p₁, p₂, r₁, r₂, hiso, hd, ⟨ha, hb⟩, hc, he⟩
    exact ⟨L', p₁, p₂, r₁, r₂, h.trans hiso, hd, ⟨ha.trans h₁.symm, hb⟩, hc.trans h₂.symm, he⟩

/-- Example.  The sheared trivial link is a split union of two unknots, although no two disjoint
balls contain its two components as they lie: the isotopy in the definition is needed. -/
theorem isSplitUnion_shearedUnlink :
    unknot.IsSplitUnion unknot shearedUnlink ∧
      ¬ ∃ (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ),
        Disjoint (Metric.closedBall p₁ r₁) (Metric.closedBall p₂ r₂) ∧
          (∀ t, shearedUnlink 0 t ∈ Metric.closedBall p₁ r₁) ∧
            ∀ t, shearedUnlink 1 t ∈ Metric.closedBall p₂ r₂ := by
  refine ⟨(isSplitUnion_iff_of_isotopic (Link.IsotopicB.refl _) (Link.IsotopicB.refl _)
    shearedUnlink_isotopic_unlink).2 isSplitUnion_unknot_unknot, ?_⟩
  rintro ⟨p₁, p₂, r₁, r₂, hd, h₁, h₂⟩
  have hr₁ : 0 ≤ r₁ := le_trans dist_nonneg (Metric.mem_closedBall.1 (h₁ 0))
  have hr₂ : 0 ≤ r₂ := le_trans dist_nonneg (Metric.mem_closedBall.1 (h₂ 0))
  obtain ⟨r, hin, hout⟩ := Link.exists_forall_dist_lt_of_disjoint_closedBall hd hr₁ hr₂
  exact shearedUnlink_not_separated_by_sphere p₁ r 0 1 (by decide) (fun t => hin _ (h₁ t))
    (fun t => hout _ (h₂ t))

/-- Property.  The split union is symmetric up to the numbering of the components: if `L` is a
split union of `L₁` and `L₂`, then `L` with the last `n` components numbered first is a split
union of `L₂` and `L₁`. -/
theorem isSplitUnion_comm
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n)}
    (h : L₁.IsSplitUnion L₂ L) :
    L₂.IsSplitUnion L₁ (L.sublink (finAddFlip : Fin (n + m) ≃ Fin (m + n)).toEmbedding) := by
  obtain ⟨L', p₁, p₂, r₁, r₂, hiso, hd, ⟨ha, h₁⟩, hb, h₂⟩ := h
  refine ⟨L'.sublink (finAddFlip : Fin (n + m) ≃ Fin (m + n)).toEmbedding, p₂, p₁, r₂, r₁,
    hiso.sublink _, hd.symm, ⟨?_, fun j t => ?_⟩, ?_, fun i t => ?_⟩
  · have e : (L'.sublink (finAddFlip : Fin (n + m) ≃ Fin (m + n)).toEmbedding).sublink
        (Fin.castAddEmb m) = L'.sublink (Fin.natAddEmb m) :=
      Link.ext fun j t => by
        show L' (finAddFlip (Fin.castAdd m j)) t = L' (Fin.natAdd m j) t
        rw [finAddFlip_apply_castAdd]
    rw [e]
    exact hb
  · show L' (finAddFlip (Fin.castAdd m j)) t ∈ Metric.closedBall p₂ r₂
    rw [finAddFlip_apply_castAdd]
    exact h₂ j t
  · have e : (L'.sublink (finAddFlip : Fin (n + m) ≃ Fin (m + n)).toEmbedding).sublink
        (Fin.natAddEmb n) = L'.sublink (Fin.castAddEmb n) :=
      Link.ext fun i t => by
        show L' (finAddFlip (Fin.natAdd n i)) t = L' (Fin.castAdd n i) t
        rw [finAddFlip_apply_natAdd]
    rw [e]
    exact ha
  · show L' (finAddFlip (Fin.natAdd n i)) t ∈ Metric.closedBall p₁ r₁
    rw [finAddFlip_apply_natAdd]
    exact h₁ i t

/-- The notion back.  A split union of a link `L₁` and a link without components is a link
isotopic to `L₁`, and conversely. -/
theorem isSplitUnion_zero_right_iff
    (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + 0)) :
    L₁.IsSplitUnion L₂ L ↔ L.IsotopicB L₁ := by
  have hsub : ∀ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + 0),
      K.sublink (Fin.castAddEmb 0) = K := fun K => Link.ext fun i t => rfl
  constructor
  · rintro ⟨L', p₁, p₂, r₁, r₂, hiso, -, ⟨ha, -⟩, -⟩
    rw [hsub] at ha
    exact hiso.trans ha
  · intro h
    obtain ⟨R, hR0, hR⟩ := L.exists_forall_norm_le
    refine ⟨L, 0, !₂[R + 1, 0, 0], R, 0, Link.IsotopicB.refl L, ?_, ⟨?_, fun i t => ?_⟩,
      Link.isotopic_of_zero _ _, fun j => j.elim0⟩
    · apply Metric.closedBall_disjoint_closedBall
      refine lt_dist_of_sq_lt ?_
      simp
      nlinarith
    · rw [hsub]
      exact h
    · rw [mem_closedBall_zero_iff]
      exact hR _ t

/-! ### Uniqueness -/

/-- Uniqueness.  Two split unions of the same two links are isotopic: the copies of the two
links, the two balls and their positions do not matter, so the split union of two links is one
link up to isotopy. -/
theorem isotopic_of_isSplitUnion
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n)}
    (h : L₁.IsSplitUnion L₂ L) (h' : L₁.IsSplitUnion L₂ K) : L.IsotopicB K := by
  obtain ⟨P, p₁, p₂, r₁, r₂, hLP, hd, ⟨hP₁, hPb₁⟩, hP₂, hPb₂⟩ := h
  obtain ⟨Q, q₁, q₂, s₁, s₂, hKQ, hd', ⟨hQ₁, hQb₁⟩, hQ₂, hQb₂⟩ := h'
  exact hLP.trans ((Link.isotopicB_of_groups_in_disjoint_balls hd hP₁ hPb₁ hP₂ hPb₂ hd' hQ₁ hQb₁
    hQ₂ hQb₂).trans hKQ.symm)

/-- Characterisation.  Given one split union `S` of two links, the split unions of these links
are exactly the links isotopic to `S`. -/
theorem isSplitUnion_iff_isotopic
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {S L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n)}
    (hS : L₁.IsSplitUnion L₂ S) : L₁.IsSplitUnion L₂ L ↔ L.IsotopicB S :=
  ⟨fun h => isotopic_of_isSplitUnion h hS, fun h =>
    (isSplitUnion_iff_of_isotopic (Link.IsotopicB.refl L₁) (Link.IsotopicB.refl L₂) h).2 hS⟩

/-- Value.  The split unions of two unknots are exactly the links isotopic to the trivial link
with two components. -/
theorem isSplitUnion_unknot_unknot_iff
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (1 + 1)} :
    unknot.IsSplitUnion unknot L ↔ L.IsotopicB (unlink (1 + 1)) :=
  isSplitUnion_iff_isotopic isSplitUnion_unknot_unknot

/-- Value.  The split unions of the trivial links with `m` and with `n` components are exactly
the links isotopic to the trivial link with `m + n` components. -/
theorem isSplitUnion_unlink_iff (m n : ℕ)
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n)} :
    (unlink m).IsSplitUnion (unlink n) L ↔ L.IsotopicB (unlink (m + n)) :=
  isSplitUnion_iff_isotopic (isSplitUnion_unlink m n)

end Knot.SplitUnionSanity
