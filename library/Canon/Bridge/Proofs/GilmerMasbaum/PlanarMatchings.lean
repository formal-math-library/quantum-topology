/-
The class of a planar piece of a link depends only on its matching.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarCircles

/-!
# Matchings of planar pieces in any three-manifold

Two links of an oriented three-manifold that agree outside coordinates of space and are planar
there along flat tangles of one matching with straight tails have classes proportional by the loop
values of their circles.

## Main results

* `Canon.Skein.BoxAlgebra.IsPlanarOver.pow_smul_mk`
-/

noncomputable section

open Set Function Filter Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling
open Complex (equivRealProdCLM)

namespace TailEnds

variable {m n : ℕ} (x : Fin m → ℝ) (x' : Fin n → ℝ)

/-- The straight half lines below the strip at the positions `x` and above it at `x'`. -/
def stripTails : Set (ℝ × ℝ) :=
  {z | z.2 ≤ -1 ∧ ∃ i, z.1 = x i} ∪ {z | 1 ≤ z.2 ∧ ∃ j, z.1 = x' j}

lemma stripTails_self : stripTails x x = rowTails x := by
  ext z
  simp only [stripTails, rowTails, le_abs', mem_union, mem_ofPred_eq]
  tauto

/-- The position of an end of a strip with the rows `x` below and `x'` above. -/
def endPosition : Fin m ⊕ Fin n → ℝ := Sum.elim x x'

/-- The side of an end: `-1` below and `1` above. -/
def endSign : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => -1) fun _ => 1

/-- The straight half line that leaves the strip at an end. -/
def endRay (z : Fin m ⊕ Fin n) : Set (ℝ × ℝ) :=
  {p | p.1 = endPosition x x' z ∧ 1 ≤ endSign z * p.2}

/-- The height at which the half line at an end leaves the disc of radius two. -/
def rimHeight (z : Fin m ⊕ Fin n) : ℝ := √(4 - endPosition x x' z ^ 2)

/-- The point in which the half line at an end leaves the disc of radius two. -/
def rimEnd (z : Fin m ⊕ Fin n) : ℝ × ℝ := (endPosition x x' z, endSign z * rimHeight x x' z)

/-- The part of the half line at an end in the disc of radius two. -/
def endSegment (z : Fin m ⊕ Fin n) : Set (ℝ × ℝ) :=
  (fun s => (endPosition x x' z, endSign z * s)) '' Icc 1 (rimHeight x x' z)

lemma endSign_eq (z : Fin m ⊕ Fin n) : endSign z = 1 ∨ endSign z = -1 := by
  cases z <;> simp [endSign]

lemma endSign_sq (z : Fin m ⊕ Fin n) : endSign z * endSign z = 1 := by
  rcases endSign_eq z with h | h <;> simp [h]

lemma stripEnd_eq (z : Fin m ⊕ Fin n) :
    stripEnd x x' (-1) 1 z = (endPosition x x' z, endSign z) := by
  cases z <;> rfl

variable {x x'} in
lemma end_injective (hx : Injective x) (hx' : Injective x') {z w : Fin m ⊕ Fin n}
    (h : endPosition x x' z = endPosition x x' w) (h' : endSign z = endSign w) : z = w := by
  cases z <;> cases w <;> simp [endPosition, endSign] at h h'
  all_goals first
    | exact congrArg _ (hx h)
    | exact congrArg _ (hx' h)
    | norm_num at h'

lemma stripTails_eq : stripTails x x' = ⋃ z, endRay x x' z := by
  ext p
  simp only [stripTails, endRay, mem_union, mem_ofPred_eq, mem_iUnion, Sum.exists, endPosition,
    endSign, Sum.elim_inl, Sum.elim_inr, neg_one_mul, one_mul]
  constructor
  · rintro (⟨h, i, hi⟩ | ⟨h, i, hi⟩)
    exacts [.inl ⟨i, hi, by linarith⟩, .inr ⟨i, hi, h⟩]
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    exacts [.inl ⟨by linarith, i, hi⟩, .inr ⟨h, i, hi⟩]

lemma one_le_abs_of_mem_stripTails {p : ℝ × ℝ} (hp : p ∈ stripTails x x') : 1 ≤ |p.2| := by
  rcases hp with ⟨h, -⟩ | ⟨h, -⟩
  exacts [le_abs'.2 (.inl h), le_abs'.2 (.inr h)]

lemma isClosed_endRay (z : Fin m ⊕ Fin n) : IsClosed (endRay x x' z) :=
  (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul continuous_snd))

lemma isPreconnected_endRay (z : Fin m ⊕ Fin n) : IsPreconnected (endRay x x' z) := by
  have h : endRay x x' z = (fun s => (endPosition x x' z, endSign z * s)) '' Ici 1 := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨endSign z * p.2, h2, Prod.ext h1.symm (by simp [← mul_assoc, endSign_sq])⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨rfl, by simpa [← mul_assoc, endSign_sq] using hs⟩
  rw [h]
  exact isPreconnected_Ici.image _ (by fun_prop)

lemma not_isBounded_endRay (z : Fin m ⊕ Fin n) : ¬ Bornology.IsBounded (endRay x x' z) := fun hb => by
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  set s := max r 0 + 1
  have hs : 1 ≤ s ∧ r < s :=
    ⟨by linarith [le_max_right r 0], by linarith [le_max_left r 0]⟩
  have := mem_closedBall_zero_iff.1 (hr (show (endPosition x x' z, endSign z * s) ∈ endRay x x' z from
    ⟨rfl, by simpa [← mul_assoc, endSign_sq] using hs.1⟩))
  rw [Prod.norm_def, max_le_iff] at this
  have h2 := this.2
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  rcases endSign_eq z with h | h <;> simp [h] at h2 <;> linarith [le_abs_self s]

variable {x x'} (hx : ∀ z, |endPosition x x' z| < 1)
include hx

lemma rimHeight_sq (z : Fin m ⊕ Fin n) :
    rimHeight x x' z ^ 2 = 4 - endPosition x x' z ^ 2 ∧ 3 / 2 < rimHeight x x' z := by
  have h := hx z
  have h2 : endPosition x x' z ^ 2 < 1 := by
    nlinarith [sq_abs (endPosition x x' z), abs_nonneg (endPosition x x' z)]
  refine ⟨Real.sq_sqrt (by linarith), ?_⟩
  rw [rimHeight, Real.lt_sqrt (by norm_num)]
  linarith

lemma rimEnd_mem_segment (z : Fin m ⊕ Fin n) : rimEnd x x' z ∈ endSegment x x' z :=
  ⟨_, ⟨by linarith [(rimHeight_sq hx z).2], le_rfl⟩, rfl⟩

lemma stripEnd_mem_segment (z : Fin m ⊕ Fin n) :
    stripEnd x x' (-1) 1 z ∈ endSegment x x' z :=
  ⟨1, ⟨le_rfl, by linarith [(rimHeight_sq hx z).2]⟩, by simp [stripEnd_eq]⟩

omit hx in
lemma endSegment_subset_ray (z : Fin m ⊕ Fin n) : endSegment x x' z ⊆ endRay x x' z := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨rfl, by simpa [← mul_assoc, endSign_sq] using hs.1⟩

lemma endRay_inter_disc (z : Fin m ⊕ Fin n) :
    endRay x x' z ∩ {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} = endSegment x x' z := by
  have hs := (rimHeight_sq hx z)
  ext p
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    replace h3 : p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2 := h3
    refine ⟨endSign z * p.2, ⟨h2, ?_⟩, Prod.ext h1.symm (by simp [← mul_assoc, endSign_sq])⟩
    have : (endSign z * p.2) ^ 2 ≤ rimHeight x x' z ^ 2 := by
      rw [mul_pow, sq (endSign z), endSign_sq, one_mul, hs.1, ← h1]
      linarith
    exact (pow_le_pow_iff_left₀ (by linarith) (by linarith) two_ne_zero).1 this
  · rintro hp
    refine ⟨endSegment_subset_ray z hp, ?_⟩
    obtain ⟨s, hs', rfl⟩ := hp
    show endPosition x x' z ^ 2 + (endSign z * s) ^ 2 ≤ 2 ^ 2
    rw [mul_pow, sq (endSign z), endSign_sq, one_mul]
    nlinarith [hs'.1, hs'.2, hs.1]

lemma eq_rimEnd_of_sq {z : Fin m ⊕ Fin n} {p : ℝ × ℝ} (hp : p ∈ endSegment x x' z)
    (h : p.1 ^ 2 + p.2 ^ 2 = 2 ^ 2) : p = rimEnd x x' z := by
  obtain ⟨s, hs, rfl⟩ := hp
  simp only [mul_pow, sq (endSign z), endSign_sq, one_mul] at h
  have hs' := rimHeight_sq hx z
  have : s = rimHeight x x' z := by nlinarith [hs.1, hs.2, hs'.1, hs'.2]
  rw [this, rimEnd]

end TailEnds

open TailEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : Space → M} {L L' : FramedLink I M}
  {R : Type*} [CommRing R] {A : Rˣ} {m n : ℕ} {x : Fin m → ℝ} {x' : Fin n → ℝ} {D : PlanarMatching m n}
  {T T' : Set (ℝ × ℝ)}

/-- The point of the plane at twice a complex number. -/
def doublePoint (z : ℂ) : ℝ × ℝ := equivRealProdCLM (((2 : ℝ) : ℂ) * z)

lemma injective_doublePoint : Injective doublePoint := fun a b h => by
  simpa [doublePoint] using equivRealProdCLM.injective h

lemma doublePoint_sq (z : ℂ) :
    (doublePoint z).1 ^ 2 + (doublePoint z).2 ^ 2 = 2 ^ 2 * ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [doublePoint]
  ring

/-- A flat tangle without circles continued by its tails is, over the disc of radius two, a
system of smooth arcs. -/
lemma exists_tangleArcs (hφ : IsPositiveEmbedding o φ) (hx : ∀ z, |endPosition x x' z| < 1)
    (hxi : Injective x) (hxi' : Injective x')
    (hT : IsPlanarTangle x x' (-1) 1 T D 0) (hT1 : ∀ p ∈ T, |p.1| < 1)
    (hL : IsPlanarOver φ L (T ∪ stripTails x x')) :
    ∃ u : Fin m ⊕ Fin n → ℝ → ℂ,
      (∀ z, PlaneCurves.IsSmoothDiscArc (u z) ∧ doublePoint (u z 0) = rimEnd x x' z ∧
        doublePoint (u z 1) = rimEnd x x' (D.partner z)) ∧
      (∀ z w, w ≠ z → w ≠ D.partner z → Disjoint (u z '' Icc 0 1) (u w '' Icc 0 1)) ∧
      (∀ z, u (D.partner z) '' Icc 0 1 = u z '' Icc 0 1) ∧
      doublePoint '' (⋃ z, u z '' Icc 0 1) =
        (T ∪ stripTails x x') ∩ {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} := by
  obtain ⟨K, O, hTeq, hK, -, hKK, -, -⟩ := hT.exists_pieces
  have hTK : T = ⋃ z, K z := by rw [hTeq, iUnion_of_empty O, union_empty]
  have hKT : ∀ z, K z ⊆ T := fun z => hTK ▸ subset_iUnion K z
  set Q : Fin m ⊕ Fin n → Set (ℝ × ℝ) :=
    fun z => K z ∪ endSegment x x' z ∪ endSegment x x' (D.partner z) with hQdef
  have hTsq : ∀ z, ∀ p ∈ K z, p.1 ^ 2 + p.2 ^ 2 < 2 := fun z p hp => by
    obtain ⟨⟨h0, h1⟩, -⟩ := (hK z).2.2.2.2 p hp
    nlinarith [hT1 p (hKT z hp), sq_abs p.1, abs_nonneg p.1]
  have hmeet : ∀ z w, ∀ p ∈ K z, p ∈ endRay x x' w → w = z ∨ w = D.partner z := by
    rintro z w p hp ⟨h1, h2⟩
    obtain ⟨⟨h3, h4⟩, hside⟩ := (hK z).2.2.2.2 p hp
    have h5 : p.2 = endSign w := by
      rcases endSign_eq w with h | h <;> rw [h] at h2 ⊢ <;> linarith
    have h6 : p.2 = -1 ∨ p.2 = 1 := by
      rcases endSign_eq w with h | h <;> rw [h5, h] <;> simp
    rcases hside h6 with e | e <;>
      [left; right] <;>
      refine end_injective hxi hxi' (by rw [← h1, e, stripEnd_eq]) (by rw [← h5, e, stripEnd_eq])
  have hQp : ∀ z, Q (D.partner z) = Q z := fun z => by
    simp only [hQdef, (hK z).2.2.2.1, D.partner_partner, union_assoc, union_comm (endSegment x x' z)]
  have hseg : ∀ z w, z ≠ w → Disjoint (endSegment x x' z) (endSegment x x' w) := fun z w hzw =>
    Set.disjoint_left.2 fun p hp hq => by
      obtain ⟨h1, h2⟩ := endSegment_subset_ray z hp
      obtain ⟨h3, h4⟩ := endSegment_subset_ray w hq
      refine hzw (end_injective hxi hxi' (h1.symm.trans h3) ?_)
      rcases endSign_eq z with e | e <;> rcases endSign_eq w with e' | e' <;>
        simp_all <;> linarith
  have hQd : ∀ z w, w ≠ z → w ≠ D.partner z → Disjoint (Q z) (Q w) := by
    intro z w h1 h2
    have h3 : D.partner w ≠ z := fun e => h2 (by rw [← e, D.partner_partner])
    have h4 : D.partner w ≠ D.partner z := fun e => h1 (D.partner_involutive.injective e)
    have hks : ∀ a b, b ≠ a → b ≠ D.partner a → Disjoint (K a) (endSegment x x' b) :=
      fun a b ha hb => Set.disjoint_left.2 fun p hp hq =>
        (hmeet a b p hp (endSegment_subset_ray b hq)).elim ha hb
    simp only [hQdef, disjoint_union_left, disjoint_union_right]
    repeat' apply And.intro
    all_goals first
      | exact hKK z w h1 h2
      | exact hks z w h1 h2
      | exact (hks w z h1.symm h3.symm).symm
      | exact hks z _ h3 h4
      | exact (hks w _ h2.symm h4.symm).symm
      | exact hseg z w h1.symm
      | exact hseg _ w h2.symm
      | exact hseg z _ h3.symm
      | exact hseg _ _ h4.symm
  have hQc : ∀ z, IsCompact (Q z) ∧ IsPreconnected (Q z) := fun z => by
    have hs : ∀ w, IsCompact (endSegment x x' w) ∧ IsPreconnected (endSegment x x' w) := fun w =>
      ⟨isCompact_Icc.image (by fun_prop), isPreconnected_Icc.image _ (by fun_prop)⟩
    obtain ⟨hc, hcon, he, hp, -⟩ := hK z
    refine ⟨(hc.union (hs z).1).union (hs _).1, IsPreconnected.union
      (stripEnd x x' (-1) 1 (D.partner z)) (.inl (hp ▸ (hK (D.partner z)).2.2.1))
      (stripEnd_mem_segment hx _) (IsPreconnected.union _ he (stripEnd_mem_segment hx _)
        hcon.isPreconnected (hs z).2) (hs _).2⟩
  have hcover : (T ∪ stripTails x x') ∩ {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} = ⋃ z, Q z := by
    rw [union_inter_distrib_right, stripTails_eq, iUnion_inter]
    simp only [endRay_inter_disc hx]
    rw [inter_eq_left.2 fun p hp => ?_, hTK]
    · refine Subset.antisymm (union_subset (iUnion_mono fun z => ?_) (iUnion_mono fun z => ?_))
        (iUnion_subset fun z => union_subset (union_subset ?_ ?_) ?_)
      exacts [subset_union_left.trans subset_union_left,
        subset_union_right.trans subset_union_left,
        subset_union_of_subset_left (subset_iUnion K z) _,
        subset_union_of_subset_right (subset_iUnion (endSegment x x') z) _,
        subset_union_of_subset_right (subset_iUnion (endSegment x x') (D.partner z)) _]
    · rw [hTK] at hp
      obtain ⟨z, hz⟩ := mem_iUnion.1 hp
      show p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2
      linarith [hTsq z p hz]
  have hQP : ∀ z, Q z ⊆ (T ∪ stripTails x x') ∩ {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} :=
    fun z => hcover ▸ subset_iUnion Q z
  have hrim : ∀ z, ∀ p ∈ Q z, p.1 ^ 2 + p.2 ^ 2 = 2 ^ 2 →
      p = rimEnd x x' z ∨ p = rimEnd x x' (D.partner z) := by
    rintro z p ((hp | hp) | hp) h
    · linarith [hTsq z p hp]
    exacts [.inl (eq_rimEnd_of_sq hx hp h), .inr (eq_rimEnd_of_sq hx hp h)]
  have hopen : ∀ z, ∀ w ∈ Q z, ∀ᶠ v in 𝓝 w, v ∈ T ∪ stripTails x x' →
      v.1 ^ 2 + v.2 ^ 2 ≤ 2 ^ 2 → v ∈ Q z := by
    intro z w hw
    have hcl : IsClosed (⋃ y ∈ {y | y ≠ z ∧ y ≠ D.partner z}, Q y) :=
      (Set.toFinite _).isClosed_biUnion fun y _ => (hQc y).1.isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds fun hm => by
      obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 hm
      exact (hQd z y hy.1 hy.2).le_bot ⟨hw, hwy⟩] with v hv hvP hvd
    obtain ⟨y, hy⟩ := mem_iUnion.1 (hcover.subset ⟨hvP, hvd⟩)
    rcases eq_or_ne y z with rfl | h1
    · exact hy
    rcases eq_or_ne y (D.partner z) with rfl | h2
    · exact hQp z ▸ hy
    exact absurd (mem_iUnion₂.2 ⟨y, ⟨h1, h2⟩, hy⟩) hv
  have htail : ∀ z, ∀ w ∈ Q z, w.1 ^ 2 + w.2 ^ 2 = 2 ^ 2 →
      w.2 ≠ 0 ∧ ∀ᶠ v in 𝓝 w, v ∈ T ∪ stripTails x x' → v.1 = w.1 := by
    intro z w hw h
    obtain ⟨y, rfl⟩ : ∃ y, rimEnd x x' y = w := by
      rcases hrim z w hw h with e | e <;> exact ⟨_, e.symm⟩
    have hs := (rimHeight_sq hx y).2
    refine ⟨mul_ne_zero (by rcases endSign_eq y with e | e <;> simp [e]) (by linarith), ?_⟩
    have hclose : ∀ᶠ v in 𝓝 (rimEnd x x' y), 1 < |v.2| ∧
        ∀ w, endPosition x x' w ≠ endPosition x x' y → v.1 ≠ endPosition x x' w := by
      refine (continuous_snd.abs.continuousAt.eventually_const_lt ?_).and (eventually_all.2 fun i => ?_)
      · show 1 < |endSign y * rimHeight x x' y|
        rw [abs_mul, abs_of_pos (show 0 < rimHeight x x' y by linarith)]
        rcases endSign_eq y with e | e <;> simp [e] <;> linarith
      · by_cases hi : endPosition x x' i = endPosition x x' y
        · exact .of_forall fun v h' => absurd hi h'
        · filter_upwards [continuous_fst.continuousAt.eventually_ne
            (show (rimEnd x x' y).1 ≠ endPosition x x' i from Ne.symm hi)] with v hv _ using hv
    filter_upwards [hclose] with v ⟨hv, hv'⟩ hvP
    rcases hvP with hvT | hvR
    · rw [hTK] at hvT
      obtain ⟨y', hy'⟩ := mem_iUnion.1 hvT
      obtain ⟨⟨h0, h1⟩, -⟩ := (hK y').2.2.2.2 v hy'
      exact absurd (abs_le.2 ⟨h0, h1⟩) hv.not_ge
    · rw [stripTails_eq] at hvR
      obtain ⟨i, hi, -⟩ := mem_iUnion.1 hvR
      by_contra hne
      exact hv' i (fun e => hne (by rw [hi, e]; rfl)) hi
  have hmem : ∀ z, rimEnd x x' z ∈ Q z := fun z => .inl (.inr (rimEnd_mem_segment hx z))
  have hend : ∀ z, (rimEnd x x' z).1 ^ 2 + (rimEnd x x' z).2 ^ 2 = 2 ^ 2 := fun z => by
    simp only [rimEnd, mul_pow, sq (endSign z), endSign_sq, one_mul, (rimHeight_sq hx z).1]
    ring
  choose u hu hu0 huimg using fun z => hL.exists_discArc hφ two_pos
    (fun w hw => (hQP z hw).1) (hQc z).1 (hQc z).2 (fun w hw => (hQP z hw).2) (hopen z) (htail z)
    (hmem z) (hend z)
  have himg : ∀ z, doublePoint '' (u z '' Icc 0 1) = Q z := fun z => by
    conv_rhs => rw [← huimg z]
    rw [image_image, image_image]
    simp only [doublePoint, image_image]
  have h0 : ∀ z, doublePoint (u z 0) = rimEnd x x' z := fun z => by
    rw [doublePoint, hu0 z, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨u, fun z => ⟨hu z, h0 z, ?_⟩, fun z w h1 h2 => ?_, fun z => ?_, ?_⟩
  · have h1 : (doublePoint (u z 1)).1 ^ 2 + (doublePoint (u z 1)).2 ^ 2 = 2 ^ 2 := by
      rw [doublePoint_sq, (hu z).norm_one]; norm_num
    rcases hrim z _ ((himg z).subset (mem_image_of_mem _ (mem_image_of_mem _
      (right_mem_Icc.2 zero_le_one)))) h1 with e | e
    · exact absurd ((hu z).injOn (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
        (injective_doublePoint (e.trans (h0 z).symm))) one_ne_zero
    · exact e
  · exact disjoint_image_iff injective_doublePoint |>.1 (by rw [himg, himg]; exact hQd z w h1 h2)
  · exact injective_doublePoint.image_injective (by rw [himg, himg, hQp])
  · rw [image_iUnion, hcover]
    simp only [himg]

/-- Flat tangles of one matching without circles hold isotopic links. -/
lemma isIsotopic_of_tangles (hφ : IsPositiveEmbedding o φ) (hx : ∀ z, |endPosition x x' z| < 1)
    (hxi : Injective x) (hxi' : Injective x') (hT : IsPlanarTangle x x' (-1) 1 T D 0) (hT1 : ∀ p ∈ T, |p.1| < 1)
    (hT' : IsPlanarTangle x x' (-1) 1 T' D 0) (hT1' : ∀ p ∈ T', |p.1| < 1)
    (hL : IsPlanarOver φ L (T ∪ stripTails x x')) (hL' : IsPlanarOver φ L' (T' ∪ stripTails x x'))
    (hout : {z ∈ L.support | z.proj ∉ range φ} = {z ∈ L'.support | z.proj ∉ range φ}) :
    L.IsIsotopic L' := by
  classical
  obtain ⟨u, hu, hud, hup, hui⟩ := exists_tangleArcs hφ hx hxi hxi' hT hT1 hL
  obtain ⟨v, hv, hvd, hvp, hvi⟩ := exists_tangleArcs hφ hx hxi hxi' hT' hT1' hL'
  set ν : Fin m ⊕ Fin n → ℕ := fun z => (finSumFinEquiv z : ℕ)
  have hν : Injective ν := Fin.val_injective.comp finSumFinEquiv.injective
  set S := {z // ν z < ν (D.partner z)}
  set r : Fin (Fintype.card S) → Fin m ⊕ Fin n := fun k => ((Fintype.equivFin S).symm k).1
  have hr : ∀ k l, k ≠ l → r l ≠ r k ∧ r l ≠ D.partner (r k) := fun k l hkl => by
    refine ⟨fun e => hkl ((Fintype.equivFin S).symm.injective (Subtype.ext e.symm)), fun e => ?_⟩
    have h1 := ((Fintype.equivFin S).symm l).2
    have h2 := ((Fintype.equivFin S).symm k).2
    change ν (r l) < ν (D.partner (r l)) at h1
    change ν (r k) < ν (D.partner (r k)) at h2
    rw [e, D.partner_partner] at h1
    omega
  have hcov : ∀ (w : Fin m ⊕ Fin n → ℝ → ℂ),
      (∀ z, w (D.partner z) '' Icc 0 1 = w z '' Icc 0 1) →
      ⋃ k, w (r k) '' Icc 0 1 = ⋃ z, w z '' Icc 0 1 := fun w hw => by
    refine (iUnion_subset fun k => subset_iUnion (fun z => w z '' Icc 0 1) (r k)).antisymm
      (iUnion_subset fun z => ?_)
    have hk : ∀ y (hy : ν y < ν (D.partner y)),
        w y '' Icc 0 1 ⊆ ⋃ k, w (r k) '' Icc 0 1 := fun y hy => by
      refine subset_iUnion_of_subset (Fintype.equivFin S ⟨y, hy⟩) ?_
      simp [r]
    rcases lt_trichotomy (ν z) (ν (D.partner z)) with h | h | h
    · exact hk z h
    · exact absurd (hν h).symm (D.partner_ne z)
    · rw [← hw]
      exact hk _ (by rwa [D.partner_partner])
  have heq : ∀ z, v z 0 = u z 0 ∧ v z 1 = u z 1 := fun z =>
    ⟨injective_doublePoint ((hv z).2.1.trans (hu z).2.1.symm),
      injective_doublePoint ((hv z).2.2.trans (hu z).2.2.symm)⟩
  -- beyond three quarters only tails are left
  have hset : ∀ {T T' : Set (ℝ × ℝ)} {u v : Fin m ⊕ Fin n → ℝ → ℂ},
      IsPlanarTangle x x' (-1) 1 T D 0 → (∀ p ∈ T, |p.1| < 1) →
      doublePoint '' (⋃ z, u z '' Icc 0 1) =
        (T ∪ stripTails x x') ∩ {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} →
      doublePoint '' (⋃ z, v z '' Icc 0 1) =
        (T' ∪ stripTails x x') ∩ {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} →
      (⋃ z, u z '' Icc 0 1) \ Metric.closedBall 0 (3 / 4) ⊆
        (⋃ z, v z '' Icc 0 1) \ Metric.closedBall 0 (3 / 4) := by
    intro T T' u v hT hT1 hui hvi w hw
    obtain ⟨hw1, hw2⟩ := hui.subset (mem_image_of_mem _ hw.1)
    refine ⟨injective_doublePoint.mem_set_image.1 (hvi.symm.subset ⟨.inr ?_, hw2⟩), hw.2⟩
    refine hw1.resolve_left fun hwT => hw.2 (mem_closedBall_zero_iff.2 ?_)
    have h1 := hT.level_mem hwT
    have h2 := doublePoint_sq w
    have h3 : (doublePoint w).1 ^ 2 ≤ 1 := by
      nlinarith [hT1 _ hwT, sq_abs (doublePoint w).1, abs_nonneg (doublePoint w).1]
    have h4 : (doublePoint w).2 ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
    nlinarith [norm_nonneg w]
  obtain ⟨mT, K, hK, hKb, hfix, hmove⟩ := PlaneCurves.exists_motion_discArcs
    (u := fun k => u (r k)) (v := fun k => v (r k)) (fun k => (hu _).1) (fun k => (hv _).1)
    (fun k l hkl => hud _ _ (hr k l hkl).1 (hr k l hkl).2)
    (fun k l hkl => hvd _ _ (hr k l hkl).1 (hr k l hkl).2)
    (fun k => (heq _).1) (fun k => (heq _).2) (ρ := 3 / 4) (by norm_num)
    (by rw [hcov u hup, hcov v hvp]; exact (hset hT hT1 hui hvi).antisymm (hset hT' hT1' hvi hui))
  -- scale it up to the disc of radius two
  have h2 : ((2 : ℝ) : ℂ) ≠ 0 := by simp
  obtain ⟨m2, hfix2, hm2⟩ := PlaneCurves.exists_motion_conj (U := Metric.ball 0 1)
    (V := Metric.ball 0 2) Metric.isOpen_ball Metric.isOpen_ball
    (e := fun z => ((2 : ℝ) : ℂ) * z) (e' := fun z => z / ((2 : ℝ) : ℂ))
    (contDiff_const.mul contDiff_id).contDiffOn (contDiff_id.div_const _).contDiffOn
    (fun z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg two_pos.le]
      linarith)
    (fun z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg two_pos.le, div_lt_one two_pos]
      exact hz)
    (fun z _ => by field_simp) (fun z _ => by field_simp) mT hK hKb hfix
  have hK2 : IsCompact ((fun z => ((2 : ℝ) : ℂ) * z) '' K) := hK.image (by fun_prop)
  obtain ⟨L₁, hiso, hL₁, hout₁⟩ := hL.exists_isIsotopic_motion hφ m2 hK2 hfix2
  suffices h : moveSet (m2.toFun 1) (T ∪ stripTails x x') = T' ∪ stripTails x x' by
    refine Relation.EqvGen.trans _ _ _ hiso (FramedLink.isIsotopic_of_support_eq ?_)
    have hsplit : ∀ J : FramedLink I M, J.support =
        {z ∈ J.support | z.proj ∉ range φ} ∪ {z ∈ J.support | z.proj ∈ range φ} := fun J => by
      ext z
      simp only [mem_union, mem_ofPred_eq]
      tauto
    rw [h] at hL₁
    rw [hsplit L₁, hsplit L', hout₁, hout, hL₁, hL']
  -- the moved set
  have hmoved : ∀ w, (fun p => equivRealProdCLM (m2.toFun 1 (equivRealProdCLM.symm p)))
      (doublePoint w) = doublePoint (mT.toFun 1 w) := fun w => by
    show equivRealProdCLM (m2.toFun 1 (equivRealProdCLM.symm (doublePoint w))) = _
    rw [doublePoint, ContinuousLinearEquiv.symm_apply_apply]
    by_cases hw : w ∈ Metric.ball (0 : ℂ) 1
    · rw [hm2 1 w hw]; rfl
    · rw [hfix 1 w fun hm => hw (hKb hm), hfix2 1 _ fun ⟨y, hy, e⟩ =>
        hw (mul_left_cancel₀ h2 e ▸ hKb hy)]
      rfl
  have hstay : ∀ p : ℝ × ℝ, ¬ p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2 →
      equivRealProdCLM (m2.toFun 1 (equivRealProdCLM.symm p)) = p := fun p hp => by
    have hn : equivRealProdCLM.symm p ∉ (fun z => ((2 : ℝ) : ℂ) * z) '' K := by
      rintro ⟨y, hy, e⟩
      refine hp ?_
      have hy1 := mem_ball_zero_iff.1 (hKb hy)
      have hd := doublePoint_sq y
      rw [show doublePoint y = p from (congrArg equivRealProdCLM e).trans
        (ContinuousLinearEquiv.apply_symm_apply _ _)] at hd
      rw [hd]
      nlinarith [norm_nonneg y]
    rw [hfix2 1 _ hn, ContinuousLinearEquiv.apply_symm_apply]
  have houter : ∀ {T : Set (ℝ × ℝ)}, IsPlanarTangle x x' (-1) 1 T D 0 → (∀ p ∈ T, |p.1| < 1) →
      (T ∪ stripTails x x') \ {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} =
        stripTails x x' \ {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} := fun {T} hT hT1 => by
    ext p
    refine ⟨fun hp => ⟨hp.1.resolve_left fun hpT => hp.2 ?_, hp.2⟩, fun hp => ⟨.inr hp.1, hp.2⟩⟩
    show p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2
    have h1 := hT.level_mem hpT
    nlinarith [hT1 p hpT, sq_abs p.1, abs_nonneg p.1, h1.1, h1.2]
  conv_lhs => rw [← inter_union_sdiff (T ∪ stripTails x x') {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2}]
  conv_rhs => rw [← inter_union_sdiff (T' ∪ stripTails x x') {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2}]
  rw [moveSet, image_union, ← hui, ← hvi, image_image, image_congr fun w _ => hmoved w,
    ← image_image doublePoint, image_congr fun p hp => hstay p hp.2, image_id',
    houter hT hT1, houter hT' hT1']
  congr 2
  rw [← hcov u hup, ← hcov v hvp, image_iUnion]
  exact iUnion_congr hmove

/-- **The class depends on the matching.** Links that agree outside coordinates of space and are
planar there along flat tangles of one matching with straight tails have classes proportional by
their numbers of circles. -/
theorem IsPlanarOver.pow_smul_mk (hE : finrank ℝ E = 3) (hφ : IsPositiveEmbedding o φ)
    (hx : ∀ i, |x i| < 1) (hx' : ∀ j, |x' j| < 1) (hxi : Injective x) (hxi' : Injective x')
    {c c' : ℕ}
    (hT : IsPlanarTangle x x' (-1) 1 T D c) (hT1 : ∀ p ∈ T, |p.1| < 1)
    (hT' : IsPlanarTangle x x' (-1) 1 T' D c') (hT1' : ∀ p ∈ T', |p.1| < 1)
    (hL : IsPlanarOver φ L (T ∪ stripTails x x')) (hL' : IsPlanarOver φ L' (T' ∪ stripTails x x'))
    (hout : {z ∈ L.support | z.proj ∉ range φ} = {z ∈ L'.support | z.proj ∉ range φ}) :
    (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ c' • SkeinModule.mk o R A L =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ c • SkeinModule.mk o R A L' := by
  have hpos : ∀ z, |endPosition x x' z| < 1 := by rintro (i | j) <;> [exact hx i; exact hx' j]
  have step : ∀ {T : Set (ℝ × ℝ)} {c : ℕ} {L : FramedLink I M},
      IsPlanarTangle x x' (-1) 1 T D c → (∀ p ∈ T, |p.1| < 1) →
      IsPlanarOver φ L (T ∪ stripTails x x') →
      ∃ T₀ L₀, IsPlanarTangle x x' (-1) 1 T₀ D 0 ∧ (∀ p ∈ T₀, |p.1| < 1) ∧
        IsPlanarOver φ L₀ (T₀ ∪ stripTails x x') ∧
        {z ∈ L₀.support | z.proj ∉ range φ} = {z ∈ L.support | z.proj ∉ range φ} ∧
        SkeinModule.mk o R A L =
          (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ c • SkeinModule.mk o R A L₀ := by
    intro T c L hT hT1 hL
    obtain ⟨K, O, hTeq, hK, hO, hKK, hKO, hOO⟩ := hT.exists_pieces
    have hKT : ∀ z, K z ⊆ T := fun z => hTeq ▸ (subset_iUnion K z).trans subset_union_left
    have hP₀ : IsClosed ((⋃ z, K z) ∪ stripTails x x') := by
      rw [stripTails_eq]
      exact (isClosed_iUnion_of_finite fun z => (hK z).1.isClosed).union
        (isClosed_iUnion_of_finite fun z => isClosed_endRay x x' z)
    have hsplit : T ∪ stripTails x x' =
        ((⋃ z, K z) ∪ stripTails x x') ∪ ⋃ i ∈ (Finset.univ : Finset (Fin c)), O i := by
      simp only [hTeq, Finset.mem_univ, iUnion_true]
      ac_rfl
    rw [hsplit] at hL
    have hdis : ∀ i, Disjoint (O i) ((⋃ z, K z) ∪ stripTails x x') := fun i => by
      refine disjoint_union_right.2 ⟨disjoint_iUnion_right.2 fun z => (hKO z i).symm, ?_⟩
      exact Set.disjoint_left.2 fun p hp hr =>
        (abs_lt.2 ((hO i).2.2 p hp)).not_ge (one_le_abs_of_mem_stripTails x x' hr)
    have hfar : ∀ w ∈ (⋃ z, K z) ∪ stripTails x x', ∃ S ⊆ (⋃ z, K z) ∪ stripTails x x',
        IsPreconnected S ∧ w ∈ S ∧ ¬ Bornology.IsBounded S := by
      intro w hw
      have hray : ∀ z, endRay x x' z ⊆ (⋃ z, K z) ∪ stripTails x x' := fun z =>
        subset_union_of_subset_right (stripTails_eq x x' ▸ subset_iUnion (endRay x x') z) _
      rcases hw with hw | hw
      · obtain ⟨z, hz⟩ := mem_iUnion.1 hw
        refine ⟨K z ∪ endRay x x' z, union_subset (subset_union_of_subset_left (subset_iUnion K z) _)
          (hray z), IsPreconnected.union _ (hK z).2.2.1
            (endSegment_subset_ray z (stripEnd_mem_segment hpos z)) (hK z).2.1.isPreconnected
            (isPreconnected_endRay x x' z), .inl hz,
          fun hb => not_isBounded_endRay x x' z (hb.subset subset_union_right)⟩
      · rw [stripTails_eq] at hw
        obtain ⟨z, hz⟩ := mem_iUnion.1 hw
        exact ⟨_, hray z, isPreconnected_endRay x x' z, hz, not_isBounded_endRay x x' z⟩
    obtain ⟨L₀, hL₀, hout₀, hmk⟩ := IsPlanarOver.exists_removeCircles (R := R) (A := A) hE hφ hP₀
      hfar (fun i => ⟨(hO i).1, (hO i).2.1⟩) hdis hOO Finset.univ L hL
    rw [Finset.card_univ, Fintype.card_fin] at hmk
    refine ⟨⋃ z, K z, L₀, ⟨⟨K, Fin.elim0, by simp, hK, fun i => i.elim0, hKK,
      fun _ i => i.elim0, fun i => i.elim0⟩⟩, fun p hp => ?_, hL₀, hout₀, hmk⟩
    obtain ⟨z, hz⟩ := mem_iUnion.1 hp
    exact hT1 p (hKT z hz)
  obtain ⟨S, J, hS, hS1, hJ, houtJ, hmk⟩ := step hT hT1 hL
  obtain ⟨S', J', hS', hS1', hJ', houtJ', hmk'⟩ := step hT' hT1' hL'
  rw [hmk, hmk', smul_smul, smul_smul, mul_comm, SkeinModule.mk_eq_mk_of_isIsotopic
    (isIsotopic_of_tangles hφ hpos hxi hxi' hS hS1 hS' hS1' hJ hJ' (by rw [houtJ, houtJ', hout]))]

end Canon.Skein.BoxAlgebra

end
