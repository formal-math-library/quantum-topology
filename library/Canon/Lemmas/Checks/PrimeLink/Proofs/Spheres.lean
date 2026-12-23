/-
Prime links of the 3-sphere through the spheres that meet them in two points.
-/
import Canon.Lemmas.Checks.PrimeLink.Proofs.Arc
import Canon.Lemmas.Checks.PrimeLink.Proofs.Picture
import Canon.Lemmas.JonesUnknot.SumSymmetry
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Prime links and spheres

`Knot.Link.IsPrime` speaks of connected sums in a standard position.  The geometric definition of a
prime link is about all spheres: every smoothly embedded 2-sphere of the 3-sphere that meets the
link transversally in exactly two points bounds a ball that meets the link in a single unknotted
arc.  The two agree, for links with any number of components, once the trivial links with one and
two components are left out.

## Main results

* `BoundsUnknottedArc`: the ball and the arc.
* `exists_isConnectedSum_of_meetsTwice`: a sphere that meets a link twice cuts it into summands.
* `boundsUnknottedArc_of_isPrime`: the spheres of a prime link.
* `isPrime_iff_forall_sphere`: the two definitions agree.
-/

open Set Metric Function
open scoped Manifold ContDiff RealInnerProductSpace

namespace Checks.PrimeLink

open Knot Knot.Link Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
private local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

variable {n n₁ n₂ : ℕ}

/-- The sphere `S` bounds a ball which meets the link `L` in a single unknotted arc: the ball and
the arc are homeomorphic to the closed unit ball of `ℝ³` and its diameter on the first axis. -/
def BoundsUnknottedArc (S : Set S3) (L : Link (𝓡 3) S3 n) : Prop :=
  ∃ B : closedBall (0 : E3) 1 → S3, Continuous B ∧ Injective B ∧ B '' {p | ‖(p : E3)‖ = 1} = S ∧
    ∀ p, B p ∈ L.carrier ↔ (p : E3) 1 = 0 ∧ (p : E3) 2 = 0

/-- A sphere that bounds a ball with an unknotted arc, carried along by a homeomorphism. -/
theorem BoundsUnknottedArc.image {S : Set S3} {L : Link (𝓡 3) S3 n} (h : BoundsUnknottedArc S L)
    {R : S3 → S3} (hR : Continuous R) (hRi : Injective R) {L' : Link (𝓡 3) S3 n₁}
    (hL : ∀ x, R x ∈ L'.carrier ↔ x ∈ L.carrier) : BoundsUnknottedArc (R '' S) L' := by
  obtain ⟨B, hB, hBi, hBS, hBL⟩ := h
  exact ⟨R ∘ B, hR.comp hB, hRi.comp hBi, by rw [image_comp, hBS], fun p => (hL _).trans (hBL p)⟩

/-- The first coordinate of a point of `ℝ³` and of its copy in the 3-sphere have the same sign. -/
theorem stereoInv_apply_zero_nonneg (x : E3) : 0 ≤ (stereoInv x : E4) 0 ↔ 0 ≤ x 0 := by
  rw [SumTubes.stereoInv_apply_zero]
  exact mul_nonneg_iff_of_pos_left (by positivity)

/-- On the right of the plane a link in sum position is its right summand, if all components but one
lie on the left. -/
theorem mem_carrier_iff_of_nonneg {k : Link (𝓡 3) E3 n} {i : Fin n} {K : Link (𝓡 3) E3 1}
    {k₁ : ℝ → E3} (h : IsSumPosition k₁ (K 0) (k i)) (hoff : ∀ j, j ≠ i → ∀ t, k j t 0 < 0) {x : S3}
    (hx : 0 ≤ (x : E4) 0) : x ∈ k.toSphere.carrier ↔ x ∈ range (K.toSphere 0) := by
  obtain ⟨⟨-, -, -, hneg⟩, ⟨c, hc, hcirc, -⟩, hr, hl⟩ := h
  rw [mem_carrier]
  constructor
  · rintro ⟨j, t, rfl⟩
    rw [toSphere_apply, stereoInv_apply_zero_nonneg] at hx
    obtain rfl : j = i := by
      by_contra hj
      exact (hoff j hj t).not_ge hx
    refine ⟨t, ?_⟩
    rw [toSphere_apply, toSphere_apply, hr t (not_lt.1 fun ht => ?_)]
    exact (hneg t ht).not_ge (by rwa [← hl t ht.le])
  · rintro ⟨t, rfl⟩
    rw [toSphere_apply, stereoInv_apply_zero_nonneg] at hx
    refine ⟨i, t, ?_⟩
    rw [toSphere_apply, toSphere_apply, hr t (not_lt.1 fun ht => ?_)]
    rw [hcirc t (ht.trans hc)] at hx
    exact ht.not_ge (by simpa using hx)

/-- **The unknotted summand.**  Let one component of a link cross the plane `x = 0` as in the
picture of a connected sum and let the others lie on the left.  If the right summand is trivial, the
plane bounds a ball with an unknotted arc. -/
theorem boundsUnknottedArc_of_right {k : Link (𝓡 3) E3 n} {i : Fin n} {K : Link (𝓡 3) E3 1}
    {k₁ : ℝ → E3} (h : IsSumPosition k₁ (K 0) (k i)) (hoff : ∀ j, j ≠ i → ∀ t, k j t 0 < 0)
    (hu : K.IsotopicB unknot) : BoundsUnknottedArc {x : S3 | (x : E4) 0 = 0} k.toSphere := by
  obtain ⟨c, hc, hcirc, hpos⟩ := h.2.1
  obtain ⟨B, hB, hBi, hBr, hB0, hBK⟩ := exists_ball_of_isotopicB_unknot hc hcirc hpos hu
  refine ⟨B, hB, hBi, ?_, fun p => ?_⟩
  · ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hB0 p).1 hp
    · obtain ⟨p, rfl⟩ := hBr.symm.subset (show 0 ≤ (x : E4) 0 from hx.ge)
      exact ⟨p, (hB0 p).2 hx, rfl⟩
  · exact (mem_carrier_iff_of_nonneg h hoff (hBr.subset (mem_range_self p))).trans (hBK p)

/-- The half turn about the `z`-axis, on the 3-sphere. -/
theorem exists_halfTurn : ∃ H : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, (∀ x, (H x : E4) 0 = -(x : E4) 0) ∧
    (∀ x, H (H x) = x) ∧ ∀ {n : ℕ} (k : Link (𝓡 3) E3 n) (x : S3),
      H x ∈ k.swapSides.toSphere.carrier ↔ x ∈ k.toSphere.carrier := by
  obtain ⟨H, -, hH⟩ := Published3.Links.DecomposingSphere.exists_turn
    (show (0 : Fin 4) ≠ 1 by decide) Real.pi
  have hHi : Injective H := H.injective
  have hx (x) : (H x : E4) = !₂[-(x : E4) 0, -(x : E4) 1, (x : E4) 2, (x : E4) 3] := by
    ext i
    rw [hH, InnerProductGeometry.coordRotation_apply]
    fin_cases i <;> simp
  have hrot (x : E3) : H (stereoInv x) = stereoInv (Knot.rotZ Real.pi x) := Subtype.ext <| by
    have h : ‖Knot.rotZ Real.pi x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [rotZ_pi]
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    rw [hx, stereoInv_apply, stereoInv_apply, h, rotZ_pi]
    ext i
    fin_cases i <;> simp [neg_div]
  refine ⟨H, fun x => by simp [hx], fun x => Subtype.ext ?_, fun k x => ?_⟩
  · rw [hx, hx]
    ext i
    fin_cases i <;> simp
  · simp only [mem_carrier, toSphere_apply, swapSides_apply, ← hrot, hHi.eq_iff]
    exact exists_congr fun j => ⟨fun ⟨t, h⟩ => ⟨_, h⟩,
      fun ⟨t, h⟩ => ⟨t - Real.pi, by rwa [sub_add_cancel]⟩⟩

/-- The half turn about the `z`-axis exchanges the two sides of the plane `x = 0`. -/
theorem BoundsUnknottedArc.of_swapSides {k : Link (𝓡 3) E3 n}
    (h : BoundsUnknottedArc {x : S3 | (x : E4) 0 = 0} k.swapSides.toSphere) :
    BoundsUnknottedArc {x : S3 | (x : E4) 0 = 0} k.toSphere := by
  obtain ⟨H, hH0, hHH, hHk⟩ := exists_halfTurn
  have hS : H '' {x : S3 | (x : E4) 0 = 0} = {x : S3 | (x : E4) 0 = 0} := by
    ext x
    exact ⟨fun ⟨y, hy, h⟩ => by rw [← h, mem_ofPred_eq, hH0, neg_eq_zero]; exact hy,
      fun hx => ⟨H x, by rw [mem_ofPred_eq, hH0, neg_eq_zero]; exact hx, hHH x⟩⟩
  rw [← hS]
  exact h.image H.continuous H.injective fun x => by rw [← hHk, hHH]

/-- **The unknotted summand, on the left.** -/
theorem boundsUnknottedArc_of_left {k : Link (𝓡 3) E3 n} {i : Fin n} {K : Link (𝓡 3) E3 1}
    {k₂ : Link (𝓡 3) E3 1} (h : IsSumPosition (K 0) (k₂ 0) (k i))
    (hoff : ∀ j, j ≠ i → ∀ t, 0 < k j t 0) (hu : K.IsotopicB unknot) :
    BoundsUnknottedArc {x : S3 | (x : E4) 0 = 0} k.toSphere := by
  refine .of_swapSides (boundsUnknottedArc_of_right (K := K.swapSides) (i := i) h.swap
    (fun j hj t => ?_) (K.isotopic_swapSides.trans hu))
  rw [swapSides_apply, rotZ_pi]
  simpa using hoff j hj _

/-- Every set of components is the range of a numbering. -/
theorem exists_embedding (A : Set (Fin n)) : ∃ (a : ℕ) (e : Fin a ↪ Fin n), range e = A := by
  classical
  exact ⟨Fintype.card A, (Fintype.equivFin A).symm.toEmbedding.trans (.subtype _), by
    rw [Function.Embedding.coe_trans, range_comp]
    simp⟩

/-- **The summands.**  Let one component of a link cross the plane `x = 0` twice, along the unit
circle, and let the others miss it.  The part of the link on either side of the plane, closed up by
half of the circle on the other side, is a link. -/
theorem exists_summands {k : Link (𝓡 3) E3 n} {i : Fin n} {η : ℝ} (hη : 0 < η)
    (hcirc : ∀ t, |Real.cos t| < η → k i t = unknotCurve t)
    (hneg : ∀ t, Real.cos t < 0 → k i t 0 < 0) (hpos : ∀ t, 0 < Real.cos t → 0 < k i t 0)
    (hoff : ∀ j, j ≠ i → (∀ t, k j t 0 < 0) ∨ ∀ t, 0 < k j t 0) :
    ∃ (a b : ℕ) (l₁ : Link (𝓡 3) E3 (1 + a)) (l₂ : Link (𝓡 3) E3 (1 + b)),
      IsSumPosition (l₁ (Fin.castAdd a 0)) (l₂ (Fin.castAdd b 0)) (k i) ∧
      (∀ m, (∀ t, l₁ (Fin.natAdd 1 m) t 0 < 0) ∧ ∃ j, j ≠ i ∧ k j = l₁ (Fin.natAdd 1 m)) ∧
      (∀ m, (∀ t, 0 < l₂ (Fin.natAdd 1 m) t 0) ∧ ∃ j, j ≠ i ∧ k j = l₂ (Fin.natAdd 1 m)) ∧
      ∀ j, j ≠ i → (∃ m, l₁ (Fin.natAdd 1 m) = k j) ∨ ∃ m, l₂ (Fin.natAdd 1 m) = k j := by
  obtain ⟨K₁, K₂, h₁, h₂, hs⟩ :=
    exists_isSumPosition_of_circle_germ (k.component i) hη hcirc hneg hpos
  obtain ⟨a, e, he⟩ := exists_embedding {j | j ≠ i ∧ ∀ t, k j t 0 < 0}
  obtain ⟨b, f, hf⟩ := exists_embedding {j | j ≠ i ∧ ∀ t, 0 < k j t 0}
  have he' (j) : e j ≠ i ∧ ∀ t, k (e j) t 0 < 0 := he.subset (mem_range_self j)
  have hf' (j) : f j ≠ i ∧ ∀ t, 0 < k (f j) t 0 := hf.subset (mem_range_self j)
  let l₁ := K₁.append (k.sublink e) fun m j s t h => by
    rw [Subsingleton.elim m 0, h₁] at h
    split_ifs at h with hs
    · exact (he' j).1 (k.injective h).1.symm
    · have h3 := (he' j).2 t
      rw [show k (e j) t = unknotCurve s from h.symm] at h3
      exact hs (by simpa [unknotCurve] using h3.le)
  let l₂ := K₂.append (k.sublink f) fun m j s t h => by
    rw [Subsingleton.elim m 0, h₂] at h
    split_ifs at h with hs
    · have h3 := (hf' j).2 t
      rw [show k (f j) t = unknotCurve s from h.symm] at h3
      exact hs.not_gt (by simpa [unknotCurve] using h3)
    · exact (hf' j).1 (k.injective h).1.symm
  have hl₁ : l₁ (Fin.castAdd a 0) = K₁ 0 := funext fun t => append_castAdd _ _ _ 0 t
  have hl₁' (j) : l₁ (Fin.natAdd 1 j) = k (e j) := funext fun t => append_natAdd _ _ _ j t
  have hl₂ : l₂ (Fin.castAdd b 0) = K₂ 0 := funext fun t => append_castAdd _ _ _ 0 t
  have hl₂' (j) : l₂ (Fin.natAdd 1 j) = k (f j) := funext fun t => append_natAdd _ _ _ j t
  refine ⟨a, b, l₁, l₂, hl₁ ▸ hl₂ ▸ hs, fun m => ?_, fun m => ?_, fun j hj => ?_⟩
  · rw [hl₁']
    exact ⟨(he' m).2, e m, (he' m).1, rfl⟩
  · rw [hl₂']
    exact ⟨(hf' m).2, f m, (hf' m).1, rfl⟩
  · rcases hoff j hj with h | h
    · obtain ⟨m, rfl⟩ := he.symm.subset (show j ∈ {j | j ≠ i ∧ ∀ t, k j t 0 < 0} from ⟨hj, h⟩)
      exact .inl ⟨m, hl₁' m⟩
    · obtain ⟨m, rfl⟩ := hf.symm.subset (show j ∈ {j | j ≠ i ∧ ∀ t, 0 < k j t 0} from ⟨hj, h⟩)
      exact .inr ⟨m, hl₂' m⟩

/-- The link is the connected sum of the two summands. -/
theorem isConnectedSum_of_summands {k : Link (𝓡 3) E3 n} {i : Fin n} {a b : ℕ}
    {l₁ : Link (𝓡 3) E3 (1 + a)} {l₂ : Link (𝓡 3) E3 (1 + b)}
    (hs : IsSumPosition (l₁ (Fin.castAdd a 0)) (l₂ (Fin.castAdd b 0)) (k i))
    (h₁ : ∀ m, (∀ t, l₁ (Fin.natAdd 1 m) t 0 < 0) ∧ ∃ j, j ≠ i ∧ k j = l₁ (Fin.natAdd 1 m))
    (h₂ : ∀ m, (∀ t, 0 < l₂ (Fin.natAdd 1 m) t 0) ∧ ∃ j, j ≠ i ∧ k j = l₂ (Fin.natAdd 1 m))
    (hk : ∀ j, j ≠ i → (∃ m, l₁ (Fin.natAdd 1 m) = k j) ∨ ∃ m, l₂ (Fin.natAdd 1 m) = k j) :
    l₁.IsConnectedSum l₂ k := by
  have hne {c : ℕ} (m : Fin c) : Fin.natAdd 1 m ≠ Fin.castAdd c 0 := fun h => by
    simpa using congrArg Fin.val h
  exact ⟨l₁, l₂, k, Fin.castAdd a 0, Fin.castAdd b 0, i, .refl _, .refl _, .refl _, hs,
    Fin.addCases (fun j hj => absurd (Subsingleton.elim j 0 ▸ rfl) hj) fun m _ => h₁ m,
    Fin.addCases (fun j hj => absurd (Subsingleton.elim j 0 ▸ rfl) hj) fun m _ => h₂ m,
    fun j hj => (hk j hj).imp (fun ⟨m, h⟩ => ⟨_, hne m, h⟩) fun ⟨m, h⟩ => ⟨_, hne m, h⟩⟩

/-- **Spheres and connected sums.**  Let a smoothly embedded sphere meet a link `L` of the 3-sphere
transversally in exactly two points.  Then `L` is a connected sum of the two links that the sphere
cuts off: a diffeomorphism `R` carries the plane `x = 0` to the sphere and a link `k` isotopic to
`L` to `L`, and `k` is the connected sum of its parts on the two sides of the plane, each closed up
by half of the unit circle on the other side. -/
theorem exists_isConnectedSum_of_meetsTwice {L : Link (𝓡 3) S3 n} {ι : S2 → S3}
    (hι : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι) (h : MeetsTwice ι L) :
    ∃ (n₁ n₂ : ℕ) (l₁ : Link (𝓡 3) E3 n₁) (l₂ : Link (𝓡 3) E3 n₂) (k : Link (𝓡 3) E3 n)
      (R : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3), l₁.IsConnectedSum l₂ k ∧ L.IsotopicB k.toSphere ∧
      R '' {x | (x : E4) 0 = 0} = range ι ∧ (∀ x, R x ∈ L.carrier ↔ x ∈ k.toSphere.carrier) ∧
      l₁.carrier = k.carrier ∩ {x | x 0 ≤ 0} ∪ unknot.carrier ∩ {x | 0 ≤ x 0} ∧
      l₂.carrier = k.carrier ∩ {x | 0 ≤ x 0} ∪ unknot.carrier ∩ {x | x 0 ≤ 0} := by
  obtain ⟨k, i, R, hiso, hRS, hRL, ⟨η, hη, hcirc⟩, hneg, hpos, hoff⟩ := exists_picture hι h
  obtain ⟨a, b, l₁, l₂, hs, h₁, h₂, hk⟩ := exists_summands hη hcirc hneg hpos hoff
  refine ⟨_, _, l₁, l₂, k, R, isConnectedSum_of_summands hs h₁ h₂ hk, hiso, hRS, hRL, ?_, ?_⟩
  all_goals
    obtain ⟨⟨c₁, hc₁, hcap₁, -⟩, ⟨c₂, hc₂, hcap₂, -⟩, hr, hl⟩ := hs
    ext x
    rw [mem_carrier, mem_union, mem_inter_iff, mem_inter_iff, mem_carrier, mem_carrier]
    constructor
  · rintro ⟨j, t, rfl⟩
    induction j using Fin.addCases with
    | left j =>
      obtain rfl := Subsingleton.elim j 0
      rcases le_total (Real.cos t) 0 with ht | ht
      · rw [← hl t ht]
        refine .inl ⟨⟨i, t, rfl⟩, ?_⟩
        rcases ht.lt_or_eq with h0 | h0
        · exact (hneg t h0).le
        · rw [mem_ofPred_eq, hcirc t (by rwa [h0, abs_zero])]
          exact ht
      · rw [hcap₁ t (hc₁.trans_le ht)]
        exact .inr ⟨⟨0, t, rfl⟩, ht⟩
    | right m =>
      obtain ⟨hm, j, -, hj⟩ := h₁ m
      exact .inl ⟨⟨j, t, congrFun hj t⟩, (hm t).le⟩
  · rintro (⟨⟨j, t, rfl⟩, hx⟩ | ⟨⟨j, t, rfl⟩, hx⟩)
    · by_cases hj : j = i
      · subst hj
        exact ⟨_, t, (hl t (not_lt.1 fun ht => (hpos t ht).not_ge hx)).symm⟩
      · rcases hk j hj with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨_, t, congrFun hm t⟩
        · exact absurd ((congrFun hm t) ▸ (h₂ m).1 t) hx.not_gt
    · exact ⟨Fin.castAdd a 0, t, hcap₁ t (hc₁.trans_le hx)⟩
  · rintro ⟨j, t, rfl⟩
    induction j using Fin.addCases with
    | left j =>
      obtain rfl := Subsingleton.elim j 0
      rcases le_total (Real.cos t) 0 with ht | ht
      · rw [hcap₂ t (ht.trans_lt hc₂)]
        exact .inr ⟨⟨0, t, rfl⟩, ht⟩
      · rw [← hr t ht]
        refine .inl ⟨⟨i, t, rfl⟩, ?_⟩
        rcases ht.lt_or_eq with h0 | h0
        · exact (hpos t h0).le
        · rw [mem_ofPred_eq, hcirc t (by rwa [← h0, abs_zero])]
          exact ht
    | right m =>
      obtain ⟨hm, j, -, hj⟩ := h₂ m
      exact .inl ⟨⟨j, t, congrFun hj t⟩, (hm t).le⟩
  · rintro (⟨⟨j, t, rfl⟩, hx⟩ | ⟨⟨j, t, rfl⟩, hx⟩)
    · by_cases hj : j = i
      · subst hj
        exact ⟨_, t, (hr t (not_lt.1 fun ht => (hneg t ht).not_ge hx)).symm⟩
      · rcases hk j hj with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact absurd ((congrFun hm t) ▸ (h₁ m).1 t) hx.not_gt
        · exact ⟨_, t, congrFun hm t⟩
    · exact ⟨Fin.castAdd b 0, t, hcap₂ t (lt_of_le_of_lt hx hc₂)⟩

/-- **Spheres and prime links.**  A smoothly embedded sphere which meets a prime link transversally
in exactly two points bounds a ball that meets the link in a single unknotted arc. -/
theorem boundsUnknottedArc_of_isPrime {L : Link (𝓡 3) S3 n} (hL : L.IsPrime) {ι : S2 → S3}
    (hι : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι) (h : MeetsTwice ι L) :
    BoundsUnknottedArc (range ι) L := by
  obtain ⟨k, i, R, hiso, hRS, hRL, ⟨η, hη, hcirc⟩, hneg, hpos, hoff⟩ := exists_picture hι h
  rw [← hRS]
  refine BoundsUnknottedArc.image (L := k.toSphere) ?_ R.continuous R.injective hRL
  obtain ⟨a, b, l₁, l₂, hs, h₁, h₂, hk⟩ := exists_summands hη hcirc hneg hpos hoff
  rcases hL.2 _ _ l₁ l₂ k hiso.symm.equivalent.unorientedEquivalent
    (isConnectedSum_of_summands hs h₁ h₂ hk) with ⟨ha, hu⟩ | ⟨hb, hu⟩
  · obtain rfl : a = 0 := by omega
    refine boundsUnknottedArc_of_left (K := l₁) (k₂ := l₂.component (Fin.castAdd b 0)) hs
      (fun j hj => ?_) (isotopicB_unknot_of_unorientedEquivalent (K := l₁) hu)
    obtain ⟨m, -⟩ | ⟨m, hm⟩ := hk j hj
    · exact m.elim0
    · exact hm ▸ (h₂ m).1
  · obtain rfl : b = 0 := by omega
    refine boundsUnknottedArc_of_right (K := l₂) hs (fun j hj => ?_)
      (isotopicB_unknot_of_unorientedEquivalent (K := l₂) hu)
    obtain ⟨m, hm⟩ | ⟨m, -⟩ := hk j hj
    · exact hm ▸ (h₁ m).1
    · exact m.elim0

/-- The open half of the 3-sphere on one side of the plane `x = 0` is connected. -/
theorem isPreconnected_half (s : ℝ) : IsPreconnected {x : S3 | 0 < s * (x : E4) 0} := by
  have h : Convex ℝ {y : E4 | 0 < s * y 0} := by
    refine convex_halfSpace_gt (f := fun y : E4 => s * y 0) ⟨fun x y => ?_, fun c x => ?_⟩ 0
    · simp [mul_add]
    · simp [mul_left_comm]
  have h0 : {y : E4 | 0 < s * y 0} ⊆ {y | y ≠ 0} := fun y hy h => by simp [h] at hy
  convert h.isPreconnected.image _ ((SphereCone.continuousOn_radial spherePole).mono h0) using 1
  ext x
  refine ⟨fun hx => ⟨x, hx, SphereCone.radial_coe _ x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rw [mem_ofPred_eq, SphereCone.coe_radial _ (h0 hy), PiLp.smul_apply, smul_eq_mul,
    mul_left_comm]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 (h0 hy))) hy

/-- The interior of a ball in the 3-sphere is open, by invariance of domain. -/
theorem isOpen_image_interior {B : closedBall (0 : E3) 1 → S3} (hB : Continuous B)
    (hBi : Injective B) : IsOpen (B '' {p | ‖(p : E3)‖ < 1}) := by
  let g : ball (0 : E3) 1 → S3 := fun p => B ⟨p, ball_subset_closedBall p.2⟩
  have hr : B '' {p | ‖(p : E3)‖ < 1} = range g := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, mem_ball_zero_iff.2 hp⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨⟨p, ball_subset_closedBall p.2⟩, mem_ball_zero_iff.1 p.2, rfl⟩
  rw [hr]
  refine (TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := 3) (fun x => ?_)
    (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩) (hB.comp (continuous_subtype_val.subtype_mk _))
    fun p q h => ?_).isOpen_range
  · have : Nonempty (ball (0 : E3) 1) := ⟨x⟩
    exact ⟨isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, mem_univ _⟩
  · exact Subtype.ext (Subtype.mk.inj (hBi h))

/-- **The two sides.**  A ball in the 3-sphere bounded by the plane `x = 0` is one of the two closed
half-spaces. -/
theorem range_eq_half {B : closedBall (0 : E3) 1 → S3} (hB : Continuous B) (hBi : Injective B)
    (hBS : B '' {p | ‖(p : E3)‖ = 1} = {x : S3 | (x : E4) 0 = 0}) :
    (∀ p : closedBall (0 : E3) 1, ‖(p : E3)‖ = 1 ↔ (B p : E4) 0 = 0) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ range B = {x : S3 | 0 ≤ s * (x : E4) 0} := by
  have h0 (p : closedBall (0 : E3) 1) : ‖(p : E3)‖ = 1 ↔ (B p : E4) 0 = 0 :=
    ⟨fun h => hBS.subset (mem_image_of_mem B h), fun h => hBi.mem_set_image.1 (hBS.symm.subset h)⟩
  have hlt (p : closedBall (0 : E3) 1) : ‖(p : E3)‖ < 1 ↔ (B p : E4) 0 ≠ 0 := by
    rw [ne_eq, ← h0]
    exact (mem_closedBall_zero_iff.1 p.2).lt_iff_ne
  have hconv : Convex ℝ {p : E3 | ‖p‖ < 1} := by simpa [ball_zero_eq] using convex_ball (0 : E3) 1
  refine ⟨h0, ?_⟩
  let o : closedBall (0 : E3) 1 := ⟨0, by simp⟩
  have ho : (B o : E4) 0 ≠ 0 := (hlt o).1 (by simp [o])
  obtain ⟨s, hs, hso⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (B o : E4) 0 := by
    rcases ho.lt_or_gt with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hpre : IsPreconnected {p : closedBall (0 : E3) 1 | ‖(p : E3)‖ < 1} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert hconv.isPreconnected using 1
    ext p
    exact ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun hp => ⟨⟨p, mem_closedBall_zero_iff.2 hp.le⟩, hp, rfl⟩⟩
  have hf : Continuous fun p => s * (B p : E4) 0 := by fun_prop
  have hpos (p : closedBall (0 : E3) 1) (hp : ‖(p : E3)‖ < 1) : 0 < s * (B p : E4) 0 := by
    by_contra h
    obtain ⟨q, hq, hq0⟩ := hpre.intermediate_value hp ((hlt o).2 ho) hf.continuousOn
      ⟨not_lt.1 h, hso.le⟩
    exact mul_ne_zero hs0 ((hlt q).1 hq) hq0
  have hsub : {x : S3 | 0 < s * (x : E4) 0} ⊆ B '' {p | ‖(p : E3)‖ < 1} := by
    refine (isPreconnected_half s).subset_of_closure_inter_subset (isOpen_image_interior hB hBi)
      ⟨B o, hso, o, (hlt o).2 ho, rfl⟩ ?_
    rintro x ⟨hx, hx'⟩
    obtain ⟨p, rfl⟩ := closure_minimal (image_subset_range B _) (isCompact_range hB).isClosed hx
    exact ⟨p, (hlt p).2 fun h => by simp [h] at hx', rfl⟩
  refine ⟨s, hs, Subset.antisymm ?_ fun x hx => ?_⟩
  · rintro _ ⟨p, rfl⟩
    by_cases hp : (B p : E4) 0 = 0
    · simp [hp]
    · exact (hpos p ((hlt p).2 hp)).le
  · rcases (show 0 ≤ s * (x : E4) 0 from hx).eq_or_lt with h | h
    · obtain ⟨p, -, rfl⟩ := hBS.symm.subset ((mul_eq_zero.1 h.symm).resolve_left hs0)
      exact mem_range_self p
    · exact image_subset_range _ _ (hsub h)

/-- A half-space that meets a link in a single arc contains no component of the link. -/
theorem not_forall_pos_of_ball {l : Link (𝓡 3) E3 n} {B : closedBall (0 : E3) 1 → S3}
    (hB : Continuous B) (hBr : range B = {x : S3 | 0 ≤ (x : E4) 0})
    (hB0 : ∀ p : closedBall (0 : E3) 1, ‖(p : E3)‖ = 1 ↔ (B p : E4) 0 = 0)
    (hBL : ∀ p, B p ∈ l.toSphere.carrier ↔ (p : E3) 1 = 0 ∧ (p : E3) 2 = 0) (j : Fin n) :
    ¬∀ t, 0 < l j t 0 := fun hj => by
  have hA : IsPreconnected {p : closedBall (0 : E3) 1 | (p : E3) 1 = 0 ∧ (p : E3) 2 = 0} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have hc : Continuous fun t : ℝ => t • (EuclideanSpace.single 0 1 : E3) := by fun_prop
    convert (isPreconnected_Icc (a := (-1 : ℝ)) (b := 1)).image _ hc.continuousOn using 1
    ext p
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      exact ⟨(q : E3) 0, abs_le.1 ((PiLp.norm_apply_le _ _).trans (mem_closedBall_zero_iff.1 q.2)),
        by ext i; fin_cases i <;> simp [h1, h2]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨_, by simpa [norm_smul] using abs_le.2 ht⟩, by simp, rfl⟩
  have hcov : B '' {p | (p : E3) 1 = 0 ∧ (p : E3) 2 = 0} ⊆
      range (l.toSphere j) ∪ ⋃ m ∈ {m | m ≠ j}, range (l.toSphere m) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨m, t, h⟩ := mem_carrier.1 ((hBL p).2 hp)
    rw [← h]
    by_cases hm : m = j
    · exact .inl (hm ▸ mem_range_self t)
    · exact .inr (mem_iUnion₂.2 ⟨m, hm, mem_range_self t⟩)
  obtain ⟨p, hp⟩ := hBr.symm.subset ((stereoInv_apply_zero_nonneg _).2 (hj 0).le)
  let e : closedBall (0 : E3) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have he : (e : E3) 1 = 0 ∧ (e : E3) 2 = 0 := by simp [e]
  have he0 : (B e : E4) 0 = 0 := (hB0 e).1 (by simp [e])
  obtain ⟨x, -, ⟨t, rfl⟩, hx⟩ := isPreconnected_closed_iff.1 (hA.image B hB.continuousOn) _ _
    (l.toSphere.isCompact_range j).isClosed
    ((toFinite _).isClosed_biUnion fun m _ => (l.toSphere.isCompact_range m).isClosed) hcov
    ⟨_, ⟨p, (hBL p).1 (hp ▸ apply_mem_carrier l.toSphere j 0), hp⟩, 0, rfl⟩
    ⟨_, ⟨e, he, rfl⟩, (hcov ⟨e, he, rfl⟩).resolve_left fun ⟨t, h⟩ => by
      rw [← h, toSphere_apply,
        Published3.Links.DecomposingSphere.stereoInv_apply_zero_eq_zero_iff] at he0
      exact (hj t).ne' he0⟩
  obtain ⟨m, hm, s, hs⟩ := mem_iUnion₂.1 hx
  exact hm (l.toSphere.injective hs).1

/-- **The trivial summand.**  If the right half-space meets a connected sum in a single unknotted
arc, the right summand is a trivial knot. -/
theorem unorientedEquivalent_of_ball {l₁ : Link (𝓡 3) E3 n₁} {l₂ : Link (𝓡 3) E3 n₂}
    {l : Link (𝓡 3) E3 n} {i₁ : Fin n₁} {i₂ : Fin n₂} {i : Fin n}
    (hs : IsSumPosition (l₁ i₁) (l₂ i₂) (l i)) (h₁ : ∀ j, j ≠ i₁ → ∀ t, l₁ j t 0 < 0)
    (h₂ : ∀ j, j ≠ i₂ → (∀ t, 0 < l₂ j t 0) ∧ ∃ j', j' ≠ i ∧ l j' = l₂ j)
    (hall : ∀ j', j' ≠ i → (∃ j, j ≠ i₁ ∧ l₁ j = l j') ∨ ∃ j, j ≠ i₂ ∧ l₂ j = l j')
    {B : closedBall (0 : E3) 1 → S3} (hB : Continuous B) (hBi : Injective B)
    (hBr : range B = {x : S3 | 0 ≤ (x : E4) 0})
    (hB0 : ∀ p : closedBall (0 : E3) 1, ‖(p : E3)‖ = 1 ↔ (B p : E4) 0 = 0)
    (hBL : ∀ p, B p ∈ l.toSphere.carrier ↔ (p : E3) 1 = 0 ∧ (p : E3) 2 = 0) :
    n₂ = 1 ∧ l₂.UnorientedEquivalent (trivialLink n₂) := by
  have hone (j) : j = i₂ := by
    by_contra hj
    obtain ⟨hpos, j', -, he⟩ := h₂ j hj
    exact not_forall_pos_of_ball hB hBr hB0 hBL j' fun t => he ▸ hpos t
  obtain rfl : n₂ = 1 := by simpa using Fintype.card_eq_one_iff.2 ⟨i₂, hone⟩
  obtain rfl : i₂ = 0 := Subsingleton.elim _ _
  have hoff (j) (hj : j ≠ i) (t) : l j t 0 < 0 := by
    rcases hall j hj with ⟨m, hm, h⟩ | ⟨m, hm, -⟩
    · rw [← h]
      exact h₁ m hm t
    · exact absurd (hone m) hm
  obtain ⟨c, hc, hcirc, hpos⟩ := hs.2.1
  refine ⟨rfl, ((isotopicB_unknot_of_ball hc hcirc hpos hB hBi hBr hB0 fun p => ?_).trans
    trivialLink_one_isotopic_unknot.symm).equivalent.unorientedEquivalent⟩
  exact (mem_carrier_iff_of_nonneg hs hoff (hBr.subset (mem_range_self p))).symm.trans (hBL p)

/-- **The trivial summand, on either side.** -/
theorem unorientedEquivalent_of_boundsUnknottedArc {l₁ : Link (𝓡 3) E3 n₁} {l₂ : Link (𝓡 3) E3 n₂}
    {l : Link (𝓡 3) E3 n} {i₁ : Fin n₁} {i₂ : Fin n₂} {i : Fin n}
    (hs : IsSumPosition (l₁ i₁) (l₂ i₂) (l i))
    (h₁ : ∀ j, j ≠ i₁ → (∀ t, l₁ j t 0 < 0) ∧ ∃ j', j' ≠ i ∧ l j' = l₁ j)
    (h₂ : ∀ j, j ≠ i₂ → (∀ t, 0 < l₂ j t 0) ∧ ∃ j', j' ≠ i ∧ l j' = l₂ j)
    (hall : ∀ j', j' ≠ i → (∃ j, j ≠ i₁ ∧ l₁ j = l j') ∨ ∃ j, j ≠ i₂ ∧ l₂ j = l j')
    (h : BoundsUnknottedArc {x : S3 | (x : E4) 0 = 0} l.toSphere) :
    (n₁ = 1 ∧ l₁.UnorientedEquivalent (trivialLink n₁)) ∨
      (n₂ = 1 ∧ l₂.UnorientedEquivalent (trivialLink n₂)) := by
  obtain ⟨B, hB, hBi, hBS, hBL⟩ := h
  obtain ⟨hB0, s, rfl | rfl, hBr⟩ := range_eq_half hB hBi hBS
  · exact .inr (unorientedEquivalent_of_ball hs (fun j hj => (h₁ j hj).1) h₂ hall hB hBi
      (by simpa using hBr) hB0 hBL)
  · obtain ⟨H, hH0, hHH, hHk⟩ := exists_halfTurn
    have hswap {m : ℕ} (K : Link (𝓡 3) E3 m) (j t) :
        K.swapSides j t 0 = -(K j (t + Real.pi) 0) := by
      rw [swapSides_apply, rotZ_pi]
      simp
    have hcongr {a b : ℕ} {K : Link (𝓡 3) E3 a} {K' : Link (𝓡 3) E3 b} {x y} (h : K x = K' y) :
        K.swapSides x = K'.swapSides y := funext fun t => by
      rw [swapSides_apply, swapSides_apply, h]
    refine .inl ((unorientedEquivalent_of_ball (l₁ := l₂.swapSides) (l₂ := l₁.swapSides)
      (l := l.swapSides) (i₁ := i₂) (i₂ := i₁) (i := i) hs.swap (fun j hj t => ?_)
      (fun j hj => ⟨fun t => ?_, ?_⟩) (fun j hj => ?_) (B := H ∘ B) (H.continuous.comp hB)
      (H.injective.comp hBi) ?_ (fun p => ?_) fun p => (hHk l _).trans (hBL p)).imp_right
        l₁.isotopic_swapSides.equivalent.unorientedEquivalent.symm.trans)
    · rw [hswap]
      linarith [(h₂ j hj).1 (t + Real.pi)]
    · rw [hswap]
      linarith [(h₁ j hj).1 (t + Real.pi)]
    · exact (h₁ j hj).2.imp fun j' h' => ⟨h'.1, hcongr h'.2⟩
    · exact (hall j hj).symm.imp (fun ⟨j', h1, h2⟩ => ⟨j', h1, hcongr h2⟩)
        fun ⟨j', h1, h2⟩ => ⟨j', h1, hcongr h2⟩
    · rw [range_comp, hBr]
      ext x
      exact ⟨fun ⟨y, hy, h⟩ => by simpa [← h, hH0] using hy,
        fun hx => ⟨H x, by simpa [hH0] using hx, hHH x⟩⟩
    · rw [hB0, Function.comp_apply, hH0, neg_eq_zero]

/-- The plane `x = 0` with the point at infinity is a smoothly embedded sphere. -/
theorem exists_isSmoothEmbedding_plane : ∃ g : S2 → S3, IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g ∧
    range g = {x : S3 | (x : E4) 0 = 0} := by
  obtain ⟨T, -, hT⟩ := Published3.Links.DecomposingSphere.exists_turn
    (show (0 : Fin 4) ≠ 3 by decide) (Real.pi / 2)
  have hc : ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : S2 → E3) := contMDiff_coe_sphere
  have hg : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (stereoInv ∘ (Subtype.val : S2 → E3)) :=
    isSmoothEmbedding_of_injective_mfderiv (by simp) (contMDiff_stereoInv.comp hc)
      (stereoInv_injective.comp Subtype.val_injective) fun p => by
        rw [mfderiv_comp p (contMDiff_stereoInv.mdifferentiable (by simp) _)
          (hc.mdifferentiable (by simp) p)]
        exact (mfderiv_stereoInv_injective _).comp (injective_mvfderiv_subtypeVal_sphere p)
  have hT0 (x) : (T x : E4) 0 = -(x : E4) 3 := by
    rw [hT, InnerProductGeometry.coordRotation_apply]
    simp
  refine ⟨T ∘ stereoInv ∘ Subtype.val, hg.diffeomorph_comp T, ?_⟩
  rw [range_comp, range_comp, Subtype.range_coe, stereoInv_image_sphere]
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, T y = x := ⟨T.symm x, T.apply_symm_apply x⟩
  rw [(show Injective T from T.injective).mem_set_image, mem_ofPred_eq, mem_ofPred_eq, hT0,
    neg_eq_zero]

/-- The plane `x = 0` meets a connected sum in standard position transversally in two points, and so
does every copy of the plane under a diffeomorphism. -/
theorem meetsTwice_of_isSumPosition {l : Link (𝓡 3) E3 n} {i : Fin n} {k₁ k₂ : ℝ → E3}
    (hs : IsSumPosition k₁ k₂ (l i)) (hoff : ∀ j, j ≠ i → ∀ t, l j t 0 ≠ 0)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) {ι : S2 → S3}
    (hι : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι) (hΦ : Φ '' {x : S3 | (x : E4) 0 = 0} = range ι) :
    MeetsTwice ι (((l.toSphere.reindex σ).reorient ε).mapDiffeo Φ) := by
  obtain ⟨⟨c₁, hc₁, hcirc₁, hneg⟩, ⟨c₂, hc₂, hcirc₂, hpos⟩, hr, hl⟩ := hs
  have hcirc (t) (h₁ : c₁ < Real.cos t) (h₂ : Real.cos t < c₂) : l i t = unknotCurve t := by
    rcases le_total 0 (Real.cos t) with h | h
    · exact (hr t h).trans (hcirc₂ t h₂)
    · exact (hl t h).trans (hcirc₁ t h₁)
  have hcos (j t) (h : l j t 0 = 0) : j = i ∧ Real.cos t = 0 := by
    obtain rfl : j = i := by
      by_contra hj
      exact hoff j hj t h
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy (Real.cos t) 0 with h1 | h1 | h1
    · exact absurd ((congrFun (congrArg _ (hl t h1.le)) 0).symm.trans h) (hneg t h1).ne
    · exact h1
    · exact absurd ((congrFun (congrArg _ (hr t h1.le)) 0).symm.trans h) (hpos t h1).ne'
  have hΦi : Injective Φ := Φ.injective
  refine ⟨?_, fun m => (transverse_iff hι hΦ (Link.contMDiff _ m)).2 fun t ht => ?_⟩
  · rw [carrier_mapDiffeo, carrier_reorient, carrier_reindex, ← hΦ, ← image_inter hΦi,
      ncard_image_of_injective _ hΦi, ncard_eq_two]
    refine ⟨stereoInv !₂[0, 1, 0], stereoInv !₂[0, -1, 0], fun h => ?_, ?_⟩
    · have h1 := congrArg (fun v : E3 => v 1) (stereoInv_injective h)
      norm_num at h1
    · have hpt (t) (ht : Real.cos t = 0) :
          l.toSphere i t = stereoInv !₂[0, Real.sin t, 0] := by
        rw [toSphere_apply, hcirc t (by rwa [ht]) (by rwa [ht]), unknotCurve, ht]
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        obtain ⟨j, t, rfl⟩ := mem_carrier.1 hx'
        obtain ⟨rfl, ht⟩ := hcos j t
          ((Published3.Links.DecomposingSphere.stereoInv_apply_zero_eq_zero_iff _).1 hx)
        rw [hpt t ht]
        have h1 := Real.sin_sq_add_cos_sq t
        rw [ht, zero_pow two_ne_zero, add_zero, sq, mul_self_eq_one_iff] at h1
        exact h1.imp (fun h => by rw [h]) fun h => by rw [h]; rfl
      · rintro (rfl | rfl)
        · refine ⟨(Published3.Links.DecomposingSphere.stereoInv_apply_zero_eq_zero_iff _).2 rfl,
            mem_carrier.2 ⟨i, Real.pi / 2, ?_⟩⟩
          rw [hpt _ Real.cos_pi_div_two, Real.sin_pi_div_two]
        · refine ⟨(Published3.Links.DecomposingSphere.stereoInv_apply_zero_eq_zero_iff _).2 rfl,
            mem_carrier.2 ⟨i, -(Real.pi / 2), ?_⟩⟩
          rw [hpt _ (by simp), Real.sin_neg, Real.sin_pi_div_two]
  · have hf (s) : (Φ.symm ((((l.toSphere.reindex σ).reorient ε).mapDiffeo Φ) m s) : E4) 0 =
        (stereoInv (l (σ m) (flip (ε m) s)) : E4) 0 := by
      rw [mapDiffeo_apply, Φ.symm_apply_apply]
      rfl
    have hcf (s) : Real.cos (flip (ε m) s) = Real.cos s := by
      cases ε m <;> simp [Link.flip]
    have h0 : (stereoInv (l (σ m) (flip (ε m) t)) : E4) 0 = 0 := by
      obtain ⟨x, hx, h⟩ := hΦ.symm.subset ht
      rw [← hf, ← h, Φ.symm_apply_apply]
      exact hx
    obtain ⟨hm, ht0⟩ := hcos _ _
      ((Published3.Links.DecomposingSphere.stereoInv_apply_zero_eq_zero_iff _).1 h0)
    rw [hcf] at ht0
    have hev : (fun s => (Φ.symm ((((l.toSphere.reindex σ).reorient ε).mapDiffeo Φ) m s) : E4) 0)
        =ᶠ[nhds t] Real.cos := by
      filter_upwards [Real.continuous_cos.continuousAt.eventually
        (Ioo_mem_nhds (ht0 ▸ hc₁) (ht0 ▸ hc₂))] with s hs
      rw [hf, hm, hcirc _ ((hcf s).symm ▸ hs.1) ((hcf s).symm ▸ hs.2),
        stereoInv_of_norm_eq_one (norm_unknotCurve _), ← hcf]
      rfl
    rw [hev.deriv_eq, Real.deriv_cos, neg_ne_zero]
    intro h
    have h1 := Real.sin_sq_add_cos_sq t
    rw [ht0, h] at h1
    norm_num at h1

/-- **Prime links and spheres.**  A link of the 3-sphere is prime if and only if it is no trivial
link with one or two components and every smoothly embedded 2-sphere that meets it transversally in
exactly two points bounds a ball that meets it in a single unknotted arc. -/
theorem isPrime_iff_forall_sphere {L : Link (𝓡 3) S3 n} :
    L.IsPrime ↔ ¬(1 ≤ n ∧ n ≤ 2 ∧ L.UnorientedEquivalent (trivialLink n).toSphere) ∧
      ∀ ι : S2 → S3, IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι → MeetsTwice ι L →
        BoundsUnknottedArc (range ι) L := by
  refine ⟨fun h => ⟨h.1, fun ι => boundsUnknottedArc_of_isPrime h⟩, fun ⟨h0, h⟩ =>
    ⟨h0, fun n₁ n₂ L₁ L₂ K hK hsum => ?_⟩⟩
  obtain ⟨l₁, l₂, l, i₁, i₂, i, hl₁, hl₂, hl, hs, h₁, h₂, hall⟩ := hsum
  obtain ⟨σ, ε, hσ⟩ := hl.toSphere.equivalent.unorientedEquivalent.trans hK
  obtain ⟨Φ, rfl⟩ := hσ.exists_mapDiffeo_sphere
  obtain ⟨g, hg, hgr⟩ := exists_isSmoothEmbedding_plane
  have hΦi : Injective Φ := Φ.injective
  have hr : Φ '' {x : S3 | (x : E4) 0 = 0} = range (Φ ∘ g) := by rw [range_comp, hgr]
  have hoff (j) (hj : j ≠ i) (t) : l j t 0 ≠ 0 := by
    rcases hall j hj with ⟨m, hm, h⟩ | ⟨m, hm, h⟩ <;> rw [← h]
    exacts [((h₁ m hm).1 t).ne, ((h₂ m hm).1 t).ne']
  have hb := (h _ (hg.diffeomorph_comp Φ) (meetsTwice_of_isSumPosition hs hoff σ ε Φ
    (hg.diffeomorph_comp Φ) hr)).image Φ.symm.continuous Φ.symm.injective (L' := l.toSphere)
      fun x => by
        obtain ⟨y, rfl⟩ : ∃ y, Φ y = x := ⟨Φ.symm x, Φ.apply_symm_apply x⟩
        rw [Φ.symm_apply_apply, carrier_mapDiffeo, carrier_reorient, carrier_reindex,
          hΦi.mem_set_image]
  rw [← hr, ← image_comp, show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply, image_id] at hb
  exact (unorientedEquivalent_of_boundsUnknottedArc hs h₁ h₂ hall hb).imp
    (fun h => ⟨h.1, hl₁.equivalent.unorientedEquivalent.symm.trans h.2⟩)
    fun h => ⟨h.1, hl₂.equivalent.unorientedEquivalent.symm.trans h.2⟩

end Checks.PrimeLink
