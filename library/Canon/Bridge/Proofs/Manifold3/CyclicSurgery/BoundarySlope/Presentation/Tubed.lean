/-
The fundamental group of the surface of a flat split tubed along one annulus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.SplitType
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.Surface
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.StableMappingClass.NonseparatingCurve.CollarBasis
import Canon.Lemmas.Surface.FirstHomology

/-!
# The group of the tubed surface with the other circles capped

Cut at the middle of its tube, the surface tubed along the annulus `l` retracts to the surface, so
by van Kampen's theorem for a collar its group is an HNN extension along the circles `l` and
`l + 1`.  As it is orientable, the two circles run oppositely in the boundary of the surface, and
with the other circles capped the group has the one relator `∏ [aᵢ, bᵢ] · [c, t]`, where `c` is
the circle `l` and `t` runs once over the tube.

## Main results

* `CyclicSurgery.Split.exists_tubedGenerators`: the generators, the relator and the kernels.
-/

open Set Function Topology Real Surface FundamentalGroup VanKampen Manifold3.CyclicSurgery
open scoped unitInterval commutatorElement
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M) (l : ℕ)

/-- The annulus with its angle as a coordinate. -/
def tubeMap (p : Circle × ℝ) : M := S.torus (p.1, Circle.exp (π * p.2 / S.num))

theorem continuous_tubeMap : Continuous S.tubeMap := S.torus.continuous.comp (by fun_prop)

/-- On one annulus the coordinates are unique. -/
theorem injOn_tubeMap : InjOn S.tubeMap (univ ×ˢ Icc (l : ℝ) (l + 1)) := by
  rintro ⟨u, t⟩ ⟨-, ht⟩ ⟨v, s⟩ ⟨-, hs⟩ h
  have h' := congrArg (fun q : (Circle × Circle) × NNReal => q.1)
    (S.isOpenEmbedding_collar.injective h)
  obtain ⟨rfl, he⟩ := Prod.ext_iff.1 h'
  obtain ⟨m, hm⟩ := S.exists_eq_add_of_exp_eq he
  have hn : (1 : ℝ) ≤ S.num := Nat.one_le_cast.2 S.num_pos
  obtain rfl : m = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h | h
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith [ht.1, hs.2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith [ht.2, hs.1]
  simpa using hm

/-- The annulus meets the surface in its two ends. -/
theorem tubeMap_mem_surface_iff {p : Circle × ℝ} (hp : p.2 ∈ Icc (l : ℝ) (l + 1)) :
    S.tubeMap p ∈ S.surface ↔ p.2 = l ∨ p.2 = l + 1 := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    have h1 := (S.collar_mem_pieceOne _).1 h.1
    have h2 := (S.collar_mem_pieceTwo _).1 h.2
    rw [S.im_exp_pow_num] at h1 h2
    have h0 : sin (π * p.2) = 0 := le_antisymm h1 h2
    have hl : sin (π * (p.2 - l)) = 0 := by
      rw [show π * p.2 = π * (p.2 - l) + l * π by ring, sin_add_nat_mul_pi, mul_eq_zero] at h0
      exact h0.resolve_left (pow_ne_zero _ (by norm_num))
    have h3 : 0 < p.2 - l := sub_pos.2 (lt_of_le_of_ne hp.1 (Ne.symm hne.1))
    have h4 : p.2 - l < 1 := by linarith [lt_of_le_of_ne hp.2 hne.2]
    exact (sin_pos_of_pos_of_lt_pi (by positivity)
      (mul_lt_of_lt_one_right pi_pos h4)).ne' hl
  · rintro (h | h)
    · rw [show S.tubeMap p = S.circle l p.1 by rw [tubeMap, h]; rfl]
      exact S.circle_mem_surface _ _
    · rw [show S.tubeMap p = S.circle (l + 1) p.1 by rw [tubeMap, h, ← Nat.cast_add_one]; rfl]
      exact S.circle_mem_surface _ _

/-- The inclusion of the surface in the tubed surface. -/
def intoTubed : C(S.surface, S.tubedAt l) :=
  ⟨Set.inclusion subset_union_left, continuous_inclusion _⟩

/-- The height along the tube. -/
def tubeHeight (s : ℝ) : ℝ := l + 1 / 2 - s / (2 * (1 + |s|))

theorem tubeHeight_mem (s : ℝ) : tubeHeight l s ∈ Ioo (l : ℝ) (l + 1) := by
  have h : |s / (2 * (1 + |s|))| < 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + |s|)), div_lt_iff₀ (by positivity)]
    linarith [abs_nonneg s]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  constructor <;> simp only [tubeHeight] <;> linarith

theorem tubeHeight_injective : Injective (tubeHeight l) := by
  intro s s' h
  have hs : (0 : ℝ) < 2 * (1 + |s|) := by positivity
  have hs' : (0 : ℝ) < 2 * (1 + |s'|) := by positivity
  have h' : s / (2 * (1 + |s|)) = s' / (2 * (1 + |s'|)) := by
    simp only [tubeHeight] at h; linarith
  rw [div_eq_div_iff hs.ne' hs'.ne'] at h'
  rcases le_or_gt 0 s with h1 | h1 <;> rcases le_or_gt 0 s' with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2] at h'; linarith
  · rw [abs_of_nonneg h1, abs_of_neg h2] at h'; nlinarith
  · rw [abs_of_neg h1, abs_of_nonneg h2] at h'; nlinarith
  · rw [abs_of_neg h1, abs_of_neg h2] at h'; linarith

/-- The open tube as a collar of its middle circle, the circle `l` on the positive side. -/
def tubeCollar (p : Circle × ℝ) : S.tubedAt l :=
  ⟨S.tubeMap (p.1, tubeHeight l p.2),
    Or.inr ⟨(p.1, tubeHeight l p.2), ⟨trivial, Ioo_subset_Icc_self (tubeHeight_mem l p.2)⟩, rfl⟩⟩

theorem isOpenEmbedding_tubeCollar [T2Space M] : IsOpenEmbedding (S.tubeCollar l) := by
  have hK : IsCompact (univ ×ˢ Icc (l : ℝ) (l + 1) : Set (Circle × ℝ)) :=
    isCompact_univ.prod isCompact_Icc
  have := isCompact_iff_compactSpace.1 hK
  let F : C((univ ×ˢ Icc (l : ℝ) (l + 1) : Set (Circle × ℝ)), M) :=
    ⟨fun p => S.tubeMap p, S.continuous_tubeMap.comp continuous_subtype_val⟩
  have hF : IsEmbedding F := (F.continuous.isClosedEmbedding
    fun p q h => Subtype.ext (S.injOn_tubeMap l p.2 q.2 h)).isEmbedding
  have hc : Continuous (tubeHeight l) := continuous_const.sub
    (continuous_id.div₀ (by fun_prop) fun s => by positivity)
  have hhe : IsEmbedding (tubeHeight l) := by
    rcases hc.strictMono_of_inj (tubeHeight_injective l) with h | h
    · exact h.isEmbedding_of_ordConnected (isPreconnected_range hc).ordConnected
    · have hn : StrictMono fun s => -tubeHeight l s := fun a b hab => neg_lt_neg (h hab)
      have := (Homeomorph.neg ℝ).isEmbedding.comp
        (hn.isEmbedding_of_ordConnected (isPreconnected_range hc.neg).ordConnected)
      simpa [Function.comp_def] using this
  have hmap : IsEmbedding fun p : Circle × ℝ =>
      (⟨(p.1, tubeHeight l p.2), trivial, Ioo_subset_Icc_self (tubeHeight_mem l p.2)⟩ :
        (univ ×ˢ Icc (l : ℝ) (l + 1) : Set (Circle × ℝ))) :=
    .of_comp (by fun_prop) continuous_subtype_val (IsEmbedding.id.prodMap hhe)
  refine ⟨.of_comp ((S.continuous_tubeMap.comp (by fun_prop)).subtype_mk _) continuous_subtype_val
    (hF.comp hmap), ?_⟩
  have hrange : range (S.tubeCollar l) = Subtype.val ⁻¹' S.surfaceᶜ := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩ h
      have hm := tubeHeight_mem l p.2
      rcases (S.tubeMap_mem_surface_iff l (p := (p.1, tubeHeight l p.2))
        (Ioo_subset_Icc_self hm)).1 h with h | h
      · exact hm.1.ne' h
      · exact hm.2.ne h
    · intro hy
      obtain ⟨⟨u, t⟩, ⟨-, ht⟩, hp⟩ := y.2.resolve_left hy
      have hne := mt (S.tubeMap_mem_surface_iff l (p := (u, t)) ht).2
        (by rw [show S.tubeMap (u, t) = (y : M) from hp]; exact hy)
      rw [not_or] at hne
      set a : ℝ := l + 1 / 2 - t with ha
      have ha1 : |a| < 1 / 2 := abs_lt.2
        ⟨by linarith [lt_of_le_of_ne ht.2 hne.2], by linarith [lt_of_le_of_ne ht.1 (Ne.symm hne.1)]⟩
      refine ⟨(u, 2 * a / (1 - 2 * |a|)), Subtype.ext ?_⟩
      show S.tubeMap (u, tubeHeight l _) = _
      rw [← hp]
      refine congrArg (fun s => S.tubeMap (u, s)) ?_
      have hden : (0 : ℝ) < 1 - 2 * |a| := by linarith
      have habs : |2 * a / (1 - 2 * |a|)| = 2 * |a| / (1 - 2 * |a|) := by
        rw [abs_div, abs_mul, abs_two, abs_of_pos hden]
      show (l : ℝ) + 1 / 2 - _ = t
      rw [habs]
      field_simp
      rw [ha]
      ring
  rw [hrange]
  exact ((S.isClosed_pieceOne.inter S.isClosed_pieceTwo).isOpen_compl).preimage
    continuous_subtype_val

/-- The middle of the tube removed, the surface is a deformation retract, and the two sides of
the middle go to the two circles. -/
theorem exists_tube_retraction [T2Space M] (hsurf : IsPathConnected S.surface) :
    ∃ U : Set (S.tubedAt l), IsOpen U ∧ Uᶜ = S.tubeCollar l '' {p | p.2 = 0} ∧ IsPathConnected U ∧
      ∃ (j : C(S.surface, U)) (r : C(U, S.surface)) (ip im : C(Circle, U)),
        (∀ y, (j y : S.tubedAt l) = S.intoTubed l y) ∧ r.comp j = ContinuousMap.id _ ∧
        (j.comp r).HomotopicRel (ContinuousMap.id U) (range j) ∧
        (∀ u, (ip u : S.tubedAt l) = S.tubeCollar l (u, 1)) ∧
        (∀ u, (im u : S.tubedAt l) = S.tubeCollar l (u, -1)) ∧
        r.comp ip = S.surfaceCircle l ∧ r.comp im = S.surfaceCircle (l + 1) := by
  classical
  set K : Set (Circle × ℝ) := univ ×ˢ Icc (l : ℝ) (l + 1) with hKdef
  have hA : S.annulus l = S.tubeMap '' K := rfl
  -- the coordinates of the annulus
  have := isCompact_iff_compactSpace.1
    (isCompact_univ.prod isCompact_Icc : IsCompact K)
  let F : C(K, M) := ⟨fun p => S.tubeMap p, S.continuous_tubeMap.comp continuous_subtype_val⟩
  have hF : IsEmbedding F := (F.continuous.isClosedEmbedding
    fun p q h => Subtype.ext (S.injOn_tubeMap l p.2 q.2 h)).isEmbedding
  have hFr : range F = S.annulus l := by
    rw [hA, image_eq_range]
    rfl
  let e : K ≃ₜ S.annulus l := hF.toHomeomorph.trans (Homeomorph.setCongr hFr)
  have he : ∀ y, S.tubeMap (e.symm y) = y := fun y => by
    conv_rhs => rw [← e.apply_symm_apply y]
    rfl
  set mid : ℝ := l + 1 / 2 with hmid
  let stop : ℝ → ℝ := fun t => mid + (t - mid) / (2 * |t - mid|)
  have hstop : ∀ t, (t < mid → stop t = l) ∧ (mid < t → stop t = l + 1) := fun t => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : t - mid ≠ 0 := (sub_neg.2 h).ne
      simp only [stop, abs_of_neg (sub_neg.2 h)]
      field_simp
      rw [hmid]; ring
    · have : t - mid ≠ 0 := (sub_pos.2 h).ne'
      simp only [stop, abs_of_pos (sub_pos.2 h)]
      field_simp
      rw [hmid]; ring
  let U : Set (S.tubedAt l) := {y | ∀ u, (y : M) ≠ S.tubeMap (u, mid)}
  have hcut : Uᶜ = S.tubeCollar l '' {p | p.2 = 0} := by
    have h0 : tubeHeight l 0 = mid := by simp [tubeHeight, hmid]
    ext y
    simp only [U, mem_compl_iff, mem_ofPred_eq, not_forall, not_ne_iff, mem_image, Prod.exists]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, 0, rfl, Subtype.ext (by rw [hu]; simp [tubeCollar, h0])⟩
    · rintro ⟨u, _, rfl, rfl⟩
      exact ⟨u, by simp [tubeCollar, h0]⟩
  have hU : IsOpen U := by
    rw [← isClosed_compl_iff, hcut]
    exact ((isCompact_univ.prod isCompact_singleton).of_isClosed_subset
      (isClosed_eq continuous_snd continuous_const)
      (fun p hp => ⟨trivial, hp⟩)).image (S.isOpenEmbedding_tubeCollar l).continuous |>.isClosed
  have hne : ∀ {y : U} (h : ((y : S.tubedAt l) : M) ∈ S.annulus l),
      (e.symm ⟨_, h⟩).1.2 ≠ mid := fun {y} h hm => y.2 (e.symm ⟨_, h⟩).1.1 (by
    rw [← hm]; exact (he ⟨_, h⟩).symm)
  -- the pushing of the tube to the surface
  let G : I × U → M := fun q =>
    if h : ((q.2 : S.tubedAt l) : M) ∈ S.annulus l then
      S.tubeMap ((e.symm ⟨_, h⟩).1.1, (1 - (q.1 : ℝ)) * (e.symm ⟨_, h⟩).1.2 +
        (q.1 : ℝ) * stop (e.symm ⟨_, h⟩).1.2)
    else (q.2 : S.tubedAt l)
  have hfix : ∀ (s : I) (y : U), ((y : S.tubedAt l) : M) ∈ S.surface →
      G (s, y) = (y : S.tubedAt l) := fun s y hy => by
    simp only [G]
    split_ifs with h
    · have hp := (e.symm ⟨_, h⟩).2.2
      have hy' : S.tubeMap (e.symm ⟨_, h⟩) ∈ S.surface := by rw [he]; exact hy
      set t := (e.symm ⟨_, h⟩).1.2
      have ht : (1 - (s : ℝ)) * t + (s : ℝ) * stop t = t := by
        rcases (S.tubeMap_mem_surface_iff l hp).1 hy' with (h' : t = l) | (h' : t = l + 1)
        · rw [(hstop t).1 (by rw [hmid]; linarith), h']; ring
        · rw [(hstop t).2 (by rw [hmid]; linarith), h']; ring
      rw [ht]
      exact he ⟨_, h⟩
    · rfl
  have hzero : ∀ y : U, G (0, y) = (y : S.tubedAt l) := fun y => by
    simp only [G]
    split_ifs with h
    · simpa using he ⟨_, h⟩
    · rfl
  have hG : Continuous G := by
    rw [← continuousOn_univ, show (univ : Set (I × U)) =
      {q : I × U | ((q.2 : S.tubedAt l) : M) ∈ S.surface} ∪
        {q : I × U | ((q.2 : S.tubedAt l) : M) ∈ S.annulus l}
      from (eq_univ_of_forall fun q : I × U => (q.2 : S.tubedAt l).2).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((S.isClosed_pieceOne.inter S.isClosed_pieceTwo).preimage (by fun_prop))
      ((hA ▸ ((isCompact_univ.prod isCompact_Icc).image S.continuous_tubeMap).isClosed).preimage
        (by fun_prop))
    · exact ContinuousOn.congr (f := fun q : I × U => ((q.2 : S.tubedAt l) : M))
        (by fun_prop) fun q hq => hfix q.1 q.2 hq
    · rw [continuousOn_iff_continuous_domRestrict]
      let c : {q : I × U | ((q.2 : S.tubedAt l) : M) ∈ S.annulus l} → Circle × ℝ := fun q =>
        (e.symm ⟨_, q.2⟩ : K)
      have hc : Continuous c := continuous_subtype_val.comp (e.symm.continuous.comp
        (Continuous.subtype_mk (by fun_prop) _))
      have hs : Continuous fun q => stop (c q).2 :=
        continuous_const.add (((continuous_snd.comp hc).sub continuous_const).div₀ (by fun_prop)
          fun q => by simpa [sub_eq_zero] using hne q.2)
      have hsc : Continuous fun q : {q : I × U | ((q.2 : S.tubedAt l) : M) ∈ S.annulus l} =>
          ((q : I × U).1 : ℝ) := by fun_prop
      refine Continuous.congr (S.continuous_tubeMap.comp ((continuous_fst.comp hc).prodMk
        ((((continuous_const (y := (1 : ℝ))).sub hsc).mul (continuous_snd.comp hc)).add
          (hsc.mul hs))))
        fun q => ?_
      simp [G, c, show ((q.1.2 : S.tubedAt l) : M) ∈ S.annulus l from q.2]
  have hmemT : ∀ q, G q ∈ S.tubedAt l := fun ⟨s, y⟩ => by
    simp only [G]
    split_ifs with h
    · refine Or.inr ⟨((e.symm ⟨_, h⟩).1.1, _), ⟨trivial, ?_⟩, rfl⟩
      have ht := (e.symm ⟨_, h⟩).2.2
      have hst : stop (e.symm ⟨_, h⟩).1.2 ∈ Icc (l : ℝ) (l + 1) := by
        rcases (hne h).lt_or_gt with h' | h'
        · rw [(hstop _).1 h']; simp
        · rw [(hstop _).2 h']; simp
      exact (convex_Icc (l : ℝ) (l + 1)) ht hst (sub_nonneg.2 s.2.2) s.2.1 (by ring)
    · exact (y : S.tubedAt l).2
  have hmemU : ∀ q, (⟨G q, hmemT q⟩ : S.tubedAt l) ∈ U := fun ⟨s, y⟩ u hu => by
    simp only [G] at hu
    split_ifs at hu with h
    · have ht := (e.symm ⟨_, h⟩).2.2
      rcases (hne h).lt_or_gt with h' | h'
      · rw [(hstop _).1 h'] at hu
        have := congrArg Prod.snd (S.injOn_tubeMap l ⟨trivial, ?_⟩
          ⟨trivial, by rw [hmid]; constructor <;> linarith⟩ hu)
        · simp only at this
          rcases s.2.1.lt_or_eq with hs | hs
          · have : (1 - (s : ℝ)) * (e.symm ⟨_, h⟩).1.2 + (s : ℝ) * l < mid := by
              nlinarith [s.2.2, ht.1]
            linarith
          · rw [← hs] at this; simp at this; exact (hne h) this
        · exact (convex_Icc (l : ℝ) (l + 1)) ht (by simp) (sub_nonneg.2 s.2.2) s.2.1 (by ring)
      · rw [(hstop _).2 h'] at hu
        have := congrArg Prod.snd (S.injOn_tubeMap l ⟨trivial, ?_⟩
          ⟨trivial, by rw [hmid]; constructor <;> linarith⟩ hu)
        · simp only at this
          rcases s.2.1.lt_or_eq with hs | hs
          · have : mid < (1 - (s : ℝ)) * (e.symm ⟨_, h⟩).1.2 + (s : ℝ) * (l + 1) := by
              nlinarith [s.2.2, ht.2]
            linarith
          · rw [← hs] at this; simp at this; exact (hne h) this
        · exact (convex_Icc (l : ℝ) (l + 1)) ht (by simp) (sub_nonneg.2 s.2.2) s.2.1 (by ring)
    · exact y.2 u hu
  let H : C(I × U, U) := ⟨fun q => ⟨⟨G q, hmemT q⟩, hmemU q⟩, (hG.subtype_mk _).subtype_mk _⟩
  have hone : ∀ y, G (1, y) ∈ S.surface := fun y => by
    simp only [G]
    split_ifs with h
    · have hst : ∀ t, t = (l : ℝ) ∨ t = l + 1 → ∀ u, S.tubeMap (u, t) ∈ S.surface :=
        fun t ht u => (S.tubeMap_mem_surface_iff l (p := (u, t))
          (by rcases ht with rfl | rfl <;> simp)).2 ht
      refine hst _ ?_ _
      rcases (hne h).lt_or_gt with h' | h'
      · exact Or.inl (by simp [(hstop _).1 h'])
      · exact Or.inr (by simp [(hstop _).2 h'])
    · exact (y : S.tubedAt l).2.resolve_right h
  have hsU : ∀ y : S.surface, S.intoTubed l y ∈ U := fun y u hu => by
    rcases (S.tubeMap_mem_surface_iff l (p := (u, mid))
      (by rw [hmid]; constructor <;> linarith)).1 (hu ▸ y.2) with h | h <;>
      (simp only [hmid] at h; linarith)
  let j : C(S.surface, U) :=
    ⟨fun y => ⟨S.intoTubed l y, hsU y⟩, (S.intoTubed l).continuous.subtype_mk _⟩
  let r : C(U, S.surface) := ⟨fun y => ⟨G (1, y), hone y⟩, (hG.comp (by fun_prop)).subtype_mk _⟩
  have hcircle : ∀ w : ℝ, tubeHeight l w ≠ mid → ∀ u, S.tubeCollar l (u, w) ∈ U :=
    fun w hw u v hv => hw (congrArg Prod.snd (S.injOn_tubeMap l
      ⟨trivial, Ioo_subset_Icc_self (tubeHeight_mem l w)⟩
      ⟨trivial, by rw [hmid]; constructor <;> linarith⟩ hv))
  have h1 : tubeHeight l 1 < mid := by simp [tubeHeight, hmid]
  have h1' : mid < tubeHeight l (-1) := by simp [tubeHeight, hmid]; norm_num
  let ip : C(Circle, U) := ⟨fun u => ⟨S.tubeCollar l (u, 1), hcircle 1 h1.ne u⟩,
    ((S.isOpenEmbedding_tubeCollar l).continuous.comp (by fun_prop)).subtype_mk _⟩
  let im : C(Circle, U) := ⟨fun u => ⟨S.tubeCollar l (u, -1), hcircle (-1) h1'.ne' u⟩,
    ((S.isOpenEmbedding_tubeCollar l).continuous.comp (by fun_prop)).subtype_mk _⟩
  have hside : ∀ (w : ℝ) (hw : tubeHeight l w ≠ mid) (u : Circle),
      G (1, ⟨S.tubeCollar l (u, w), hcircle w hw u⟩) =
        S.tubeMap (u, stop (tubeHeight l w)) := fun w hw u => by
    have h : (S.tubeCollar l (u, w) : M) ∈ S.annulus l :=
      ⟨(u, tubeHeight l w), ⟨trivial, Ioo_subset_Icc_self (tubeHeight_mem l w)⟩, rfl⟩
    have he' : (e.symm ⟨_, h⟩ : Circle × ℝ) = (u, tubeHeight l w) :=
      S.injOn_tubeMap l (e.symm ⟨_, h⟩).2
        ⟨trivial, Ioo_subset_Icc_self (tubeHeight_mem l w)⟩ (he ⟨_, h⟩)
    simp only [G]
    rw [dif_pos h, he']
    simp
  have hpc : IsPathConnected U := by
    have : PathConnectedSpace S.surface := isPathConnected_iff_pathConnectedSpace.1 hsurf
    rw [isPathConnected_iff_pathConnectedSpace]
    have hr : ∀ y : U, Joined y (j (r y)) := fun y =>
      ⟨{ toFun := fun s => H (s, y)
         continuous_toFun := by fun_prop
         source' := Subtype.ext (Subtype.ext (hzero y))
         target' := Subtype.ext (Subtype.ext rfl) }⟩
    obtain ⟨a⟩ : Nonempty S.surface := PathConnectedSpace.nonempty
    exact ⟨⟨j a⟩, fun y z => (hr y).trans (((PathConnectedSpace.joined (r y) (r z)).map
      j.continuous).trans (hr z).symm)⟩
  refine ⟨U, hU, hcut, hpc, j, r, ip, im, fun y => rfl, ContinuousMap.ext fun y =>
    Subtype.ext (hfix 1 _ y.2), ⟨ContinuousMap.HomotopyRel.symm
      { toFun := H
        continuous_toFun := H.continuous
        map_zero_left := fun y => Subtype.ext (Subtype.ext (hzero y))
        map_one_left := fun y => Subtype.ext (Subtype.ext rfl)
        prop' := ?_ }⟩, fun u => rfl, fun u => rfl, ?_, ?_⟩
  · rintro s _ ⟨y, rfl⟩
    exact Subtype.ext (Subtype.ext (hfix s _ y.2))
  · ext u
    show G (1, ⟨S.tubeCollar l (u, 1), hcircle 1 h1.ne u⟩) = S.circle l u
    rw [hside 1 h1.ne, (hstop _).1 h1]
    rfl
  · ext u
    show G (1, ⟨S.tubeCollar l (u, -1), hcircle (-1) h1'.ne' u⟩) = S.circle (l + 1) u
    rw [hside (-1) h1'.ne', (hstop _).2 h1', tubeMap, ← Nat.cast_add_one]
    rfl

/-- The circle kernel of the surface goes into that of the tubed surface. -/
theorem map_circleKernel_le (L : Set ℕ) (x : S.surface) :
    S.circleKernel x L ≤
      (S.circleKernel (S.intoTubed l x) L).comap (FundamentalGroup.map (S.intoTubed l) x) := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨k, hk, f, hf, y, c, c', rfl⟩
  refine Subgroup.subset_normalClosure ⟨k, hk, (S.intoTubed l).comp f, fun u => hf u, y,
    c.map (S.intoTubed l).continuous, c', ?_⟩
  show qmk (((c.trans (c'.map f.continuous)).trans c.symm).map (S.intoTubed l).continuous) = _
  rw [Path.map_trans, Path.map_trans, Path.map_symm]
  rfl

/-- On an orientable tubed surface a parity that kills the other circles lifts. -/
theorem exists_int_lift_tubedAt {g' : ℕ} (hT : IsOfType (S.tubedAt l) g' (2 * S.num - 2) 0)
    (hTb : ∀ y : S.tubedAt l, ¬ IsPlanarAt y ↔ ∃ k u, S.circle k u = y ∧
      ¬ k ≡ l [MOD 2 * S.num] ∧ ¬ k ≡ l + 1 [MOD 2 * S.num])
    (z : S.tubedAt l) (Ψ : FundamentalGroup (S.tubedAt l) z →* Multiplicative (ZMod 2))
    (hΨ : S.circleKernel z (S.otherCircles l) ≤ Ψ.ker) :
    ∃ χ : FundamentalGroup (S.tubedAt l) z →* Multiplicative ℤ,
      S.circleKernel z (S.otherCircles l) ≤ χ.ker ∧
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp χ = Ψ := by
  have hn := S.num_pos
  rcases Nat.eq_zero_or_pos (2 * S.num - 2) with h0 | h0
  · have hL : ∀ k, k ∉ S.otherCircles l := fun k hk => by
      obtain ⟨h1, h2⟩ := hk
      have hnum : 2 * S.num = 2 := by omega
      rw [hnum] at h1 h2
      simp only [Nat.ModEq] at h1 h2
      omega
    have hbot : S.circleKernel z (S.otherCircles l) = ⊥ := by
      refine eq_bot_iff.2 (Subgroup.normalClosure_le_normal ?_)
      rintro _ ⟨k, hk, -⟩
      exact absurd hk (hL k)
    rw [h0] at hT
    obtain ⟨E⟩ := hT.nonempty_addEquiv_abelianization_of_closed z
    let Ψ' : (Fin (2 * g') → ℤ) →+ ZMod 2 :=
      (MonoidHom.toAdditive (Abelianization.lift Ψ)).comp E.symm.toAddMonoidHom
    choose c hc using fun i => ZMod.intCast_surjective (Ψ' (Pi.single i 1))
    let χ' : (Fin (2 * g') → ℤ) →+ ℤ :=
      ∑ i, (AddMonoidHom.mulLeft (c i)).comp (Pi.evalAddMonoidHom (fun _ => ℤ) i)
    have hred : (Int.castAddHom (ZMod 2)).comp χ' = Ψ' := by
      refine AddMonoidHom.functions_ext _ _ _ fun i a => ?_
      rw [show (Pi.single i a : Fin (2 * g') → ℤ) = a • Pi.single i 1 by
        rw [← Pi.single_smul]; simp, map_zsmul, map_zsmul]
      simp [χ', Pi.single_apply, hc]
    refine ⟨(AddMonoidHom.toMultiplicativeRight
      (χ'.comp E.toAddMonoidHom)).comp Abelianization.of, hbot ▸ bot_le, MonoidHom.ext fun a => ?_⟩
    have h := DFunLike.congr_fun hred (E (Additive.ofMul (Abelianization.of a)))
    simp only [Ψ', AddMonoidHom.coe_comp, Function.comp_apply] at h
    refine (congrArg Multiplicative.ofAdd h).trans ?_
    show Abelianization.lift Ψ (E.symm (E (Additive.ofMul (Abelianization.of a)))).toMul = Ψ a
    rw [E.symm_apply_apply]
    exact Abelianization.lift_apply_of Ψ a
  · obtain ⟨m, hm⟩ : ∃ m, 2 * S.num - 2 = m + 1 := ⟨2 * S.num - 3, by omega⟩
    rw [hm] at hT
    let γ : Fin (m + 1) → C(Circle, S.tubedAt l) := fun i =>
      (S.intoTubed l).comp (S.surfaceCircle (l + 2 + i))
    have hk : ∀ i : Fin (m + 1), l + 2 + i ∈ S.otherCircles l := fun i => by
      have hi := i.2
      constructor <;> intro h <;>
        exact absurd (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 h.symm))
          (by omega)
    obtain ⟨Φ, hΦ⟩ := StableMappingClass.exists_mulEquiv_circles hT γ
      (fun i u v h => congrArg (fun q : (Circle × Circle) × NNReal => q.1.1)
        (S.isOpenEmbedding_collar.injective (congrArg Subtype.val h)))
      (fun i u => (hTb _).2 ⟨_, u, rfl, hk i⟩)
      (fun i j hij => disjoint_left.2 fun y ⟨u, hu⟩ ⟨v, hv⟩ => hij (by
        have h : l + 2 + i ≡ l + 2 + j [MOD 2 * S.num] :=
          S.modEq_of_circle_eq (congrArg Subtype.val (hu.trans hv.symm))
        exact Fin.ext ((Nat.ModEq.add_left_cancel' _ h).eq_of_lt_of_lt
          (by have := i.2; omega) (by have := j.2; omega)))) z
    have hkill : ∀ i, (Ψ.comp Φ.symm.toMonoidHom) (peripheralWord g' m i) = 1 := fun i => by
      obtain ⟨δ, y, hy, hΦy⟩ := hΦ i
      have h1 : Ψ y = 1 := MonoidHom.mem_ker.1 (hΨ
        (S.mem_circleKernel_of_representsLoop (hk i) _ (fun u => rfl) hy))
      rw [← Φ.symm_apply_apply y, hΦy] at h1
      rcases Int.units_eq_one_or δ with rfl | rfl <;> simpa using h1
    obtain ⟨χ, hχ, hred⟩ := exists_int_lift _ hkill
    refine ⟨χ.comp Φ.toMonoidHom, S.circleKernel_le_of_representsLoop _ fun k hkL f hf => ?_, ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), k ≡ l + 2 + i [MOD 2 * S.num] := by
        have hpos : (0 : ℤ) < 2 * S.num := by omega
        obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le
          (Int.emod_nonneg ((k : ℤ) - (l + 2 : ℕ)) hpos.ne')
        have hlt : i < 2 * S.num := by
          have := hi ▸ Int.emod_lt_of_pos ((k : ℤ) - (l + 2 : ℕ)) hpos
          omega
        have hcong : k ≡ l + 2 + i [MOD 2 * S.num] := by
          refine Nat.modEq_iff_dvd.2 ⟨-(((k : ℤ) - (l + 2 : ℕ)) / (2 * S.num)), ?_⟩
          have := Int.emod_add_mul_ediv ((k : ℤ) - (l + 2 : ℕ)) (2 * S.num)
          rw [hi] at this
          push_cast at this ⊢
          linarith
        refine ⟨⟨i, not_le.1 fun hge => ?_⟩, hcong⟩
        rcases (show i = m + 1 ∨ i = m + 2 by omega) with hi' | hi'
        · exact hkL.1 (hcong.trans (by
            rw [show l + 2 + i = l + 2 * S.num by omega]; exact Nat.add_modEq_right))
        · exact hkL.2 (hcong.trans (by
            rw [show l + 2 + i = l + 1 + 2 * S.num by omega]; exact Nat.add_modEq_right))
      obtain ⟨δ, y, hy, hΦy⟩ := hΦ i
      have hf' : f = γ i := ContinuousMap.ext fun u => Subtype.ext (by
        rw [hf u, S.circle_eq_of_modEq hi]; rfl)
      exact ⟨y, hf' ▸ hy, by rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hΦy, map_zpow,
        hχ, one_zpow]⟩
    · rw [← MonoidHom.comp_assoc, hred, MonoidHom.comp_assoc]
      exact MonoidHom.ext fun a => by simp

/-- **The generators of the tubed surface.**  With generators `θ₀` of the surface off the circles
`l` and `l + 1` the group of the tubed surface, off the other circles, has one more generator and
the one relator. -/
theorem exists_tubedGenerators [T2Space M] (hsurf : IsPathConnected S.surface) {g m g' : ℕ}
    (hm : 2 * S.num = m + 1) (hm0 : 0 < m)
    (hT : IsOfType (S.tubedAt l) g' (2 * S.num - 2) 0)
    (hTb : ∀ y : S.tubedAt l, ¬ IsPlanarAt y ↔ ∃ k u, S.circle k u = y ∧
      ¬ k ≡ l [MOD 2 * S.num] ∧ ¬ k ≡ l + 1 [MOD 2 * S.num])
    {x : S.surface} {Φ : FundamentalGroup S.surface x ≃* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)}
    (hΦ : ∀ j, ∃ (δ : ℤˣ) (y : FundamentalGroup S.surface x),
      RepresentsLoop y (S.surfaceCircle (l + 2 * S.num - (j : Fin (m + 1)))) ∧
        Φ y = peripheralWord g m j ^ (δ : ℤ)) :
    ∃ θ : FreeGroup ((Fin g × Fin 2) ⊕ Fin 2) →* FundamentalGroup (S.tubedAt l) (S.intoTubed l x),
      θ.comp offCircle =
        (FundamentalGroup.map (S.intoTubed l) x).comp (Φ.symm.toMonoidHom.comp (pairHom g hm0)) ∧
      (S.circleKernel (S.intoTubed l x) (S.otherCircles l)).comap θ =
        Subgroup.normalClosure {tubedRelator (Port.SurfaceWord.orientableWord g)} ∧
      θ.range ⊔ S.circleKernel (S.intoTubed l x) (S.otherCircles l) = ⊤ := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨U, hU, hcut, hUc, j, r, ip, im, hj, hrj, hjr, hip, him, hr₀, hr₁⟩ :=
    S.exists_tube_retraction l hsurf
  have hΦc := S.isOpenEmbedding_tubeCollar l
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUc
  have hsU : ∀ y, S.intoTubed l y ∈ U := fun y => hj y ▸ (j y).2
  obtain rfl : j = ⟨fun y => ⟨S.intoTubed l y, hsU y⟩,
      (S.intoTubed l).continuous.subtype_mk _⟩ :=
    ContinuousMap.ext fun y => Subtype.ext (hj y)
  set j : C(S.surface, U) := ⟨fun y => ⟨S.intoTubed l y, hsU y⟩,
    (S.intoTubed l).continuous.subtype_mk _⟩ with hjdef
  let ι : FundamentalGroup U (j x) →* FundamentalGroup (S.tubedAt l) (S.intoTubed l x) :=
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (j x)
  let i : FundamentalGroup S.surface x →* FundamentalGroup (S.tubedAt l) (S.intoTubed l x) :=
    FundamentalGroup.map (S.intoTubed l) x
  let jW : FundamentalGroup S.surface x →* FundamentalGroup U (j x) := mapOfEq j rfl
  have hrx : r (j x) = x := DFunLike.congr_fun hrj x
  let rU : FundamentalGroup U (j x) →* FundamentalGroup S.surface x := mapOfEq r hrx
  have hjrU : ∀ a, jW (rU a) = a := fun a =>
    (DFunLike.congr_fun (mapOfEq_comp r j hrx rfl (congrArg j hrx)) a).trans
      (DFunLike.congr_fun (mapOfEq_eq_id_of_homotopicRel
        (let ⟨H⟩ := hjr
         ⟨{ toHomotopy := H.toHomotopy
            prop' := fun s y hy => H.prop' s y (by rw [mem_singleton_iff.1 hy]; exact ⟨x, rfl⟩) }⟩)
        _) a)
  have hrjW : ∀ a, rU (jW a) = a := fun a => by
    refine (DFunLike.congr_fun (mapOfEq_comp j r rfl hrx hrx) a).trans ?_
    simp only [hrj]
    exact DFunLike.congr_fun (mapOfEq_eq_id_of_homotopicRel (ContinuousMap.HomotopicRel.refl _) _) a
  have hιj : ∀ a, ι (jW a) = i a := fun a => by
    show FundamentalGroup.map _ _ (mapOfEq j rfl a) = _
    rw [mapOfEq_rfl_apply, ← map_comp_apply]
    rfl
  -- the crossing loop
  let δp : Path (j x) (ip 1) := PathConnectedSpace.somePath _ _
  let δm : Path (j x) (im 1) := PathConnectedSpace.somePath _ _
  set v : FundamentalGroup (S.tubedAt l) (S.intoTubed l x) :=
    fromPath (qmk (crossLoop hΦc.continuous ip im hip him δp δm))
  set gen : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  set cp := pushHom ip δp gen
  set cm := pushHom im δm gen
  have hvrel : v * ι cp * v⁻¹ = ι cm :=
    crossLoop_mul_map_pushHom hΦc hUc hcut ip im hip him δp δm gen
  have hrep : ∀ (f : C(Circle, U)) (d : Path (j x) (f 1)),
      RepresentsLoop (rU (pushHom f d gen)) (r.comp f) := fun f d =>
    (((representsLoop_mulEquivOfPath_iff d.symm).2
      ((representsLoop_circleClass (ContinuousMap.id Circle)).map f)).map_of_eq r hrx)
  have hword : ∀ (k : Fin (m + 1)) (f : C(Circle, S.surface)) (a : FundamentalGroup S.surface x),
      f = S.surfaceCircle (l + 2 * S.num - k) → RepresentsLoop a f →
      ∃ (c : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)) (e : ℤˣ),
        Φ a = c * peripheralWord g m k ^ (e : ℤ) * c⁻¹ := by
    rintro k f a rfl ha
    obtain ⟨e, y, hy, hye⟩ := hΦ k
    obtain ⟨c, hc⟩ := isConj_iff.1 (hy.isConj ha)
    exact ⟨Φ c, e, by rw [← hc, map_mul, map_mul, map_inv, hye]⟩
  have hfirst : S.circle (l + 2 * S.num - ((0 : Fin (m + 1)) : ℕ)) = S.circle l :=
    S.circle_eq_of_modEq ((S.index_cases hm 0).1.2 rfl)
  have hlast : S.circle (l + 2 * S.num - (Fin.last m : ℕ)) = S.circle (l + 1) :=
    S.circle_eq_of_modEq ((S.index_cases hm _).2.2 rfl)
  obtain ⟨c₀, e₀, hc₀⟩ := hword 0 _ _ (hr₀.trans (ContinuousMap.ext fun u =>
    Subtype.ext (DFunLike.congr_fun hfirst.symm u))) (hrep ip δp)
  obtain ⟨c₁, e₁, hc₁⟩ := hword (Fin.last m) _ _ (hr₁.trans (ContinuousMap.ext fun u =>
    Subtype.ext (DFunLike.congr_fun hlast.symm u))) (hrep im δm)
  have hext : ∀ {H : Type} [Group H] (F : FundamentalGroup U (j x) →* H) (h : H),
      h * F cp * h⁻¹ = F cm →
      ∃ Ψ : FundamentalGroup (S.tubedAt l) (S.intoTubed l x) →* H, Ψ.comp ι = F ∧ Ψ v = h := by
    intro H _ F h hh
    refine exists_monoidHom_of_collar hΦc hU hUc hcut ip im hip him δp δm F h fun β => ?_
    obtain ⟨n, rfl⟩ := StableMappingClass.forall_mem_zpowers_circleClass_id β
    change h * F (pushHom ip δp (gen ^ n)) * h⁻¹ = F (pushHom im δm (gen ^ n))
    simp only [map_zpow]
    rw [← conj_zpow, hh]
  set cap := cappedHom g m with hcap
  set K := S.circleKernel (S.intoTubed l x) (S.otherCircles l) with hK
  have hKS : S.circleKernel x (S.otherCircles l) ≤ (cap.comp Φ.toMonoidHom).ker :=
    S.otherCircles_le_ker hm hm0 hΦ
  -- what kills the capped words kills the other circles of the tubed surface
  have hKle : ∀ {H : Type} [Group H] (Ψ : FundamentalGroup (S.tubedAt l) (S.intoTubed l x) →* H)
      (f : FreeGroup ((Fin g × Fin 2) ⊕ Unit) →* H),
      (∀ a, Ψ (i a) = f (cap (Φ a))) → K ≤ Ψ.ker := by
    intro H _ Ψ f hf
    refine S.circleKernel_le_of_representsLoop Ψ fun k hk F hF => ?_
    have : PathConnectedSpace S.surface := isPathConnected_iff_pathConnectedSpace.1 hsurf
    obtain ⟨y, hy⟩ := exists_representsLoop x (S.surfaceCircle k)
    refine ⟨i y, ?_, ?_⟩
    · rw [show F = (S.intoTubed l).comp (S.surfaceCircle k) from
        ContinuousMap.ext fun u => Subtype.ext (hF u)]
      exact hy.map _
    · rw [hf, show cap (Φ y) = 1 from MonoidHom.mem_ker.1 (hKS
        (S.mem_circleKernel_of_representsLoop hk _ (fun u => rfl) hy)), map_one]
  have hp₀ : cap (peripheralWord g m 0) = FreeGroup.of (Sum.inr ()) := by
    rw [hcap, cappedHom_peripheralWord hm0, if_pos rfl]
  have hp₁ : cap (peripheralWord g m (Fin.last m)) =
      (FreeGroup.map Sum.inl (Port.SurfaceWord.orientableWord g) *
        FreeGroup.of (Sum.inr ()))⁻¹ := by
    rw [hcap, cappedHom_peripheralWord hm0, if_neg (fun h => hm0.ne'
      (by simpa using congrArg Fin.val h)), if_pos rfl]
  -- the two circles run oppositely
  obtain rfl : e₁ = -e₀ := by
    by_contra hne
    obtain rfl : e₁ = e₀ := by
      rcases Int.units_eq_one_or e₀ with rfl | rfl <;>
        rcases Int.units_eq_one_or e₁ with rfl | rfl <;> first | rfl | exact absurd (by simp) hne
    let p : FreeGroup ((Fin g × Fin 2) ⊕ Unit) →* Multiplicative (ZMod 2) :=
      FreeGroup.lift (Sum.elim (fun _ => 1) fun _ => Multiplicative.ofAdd 1)
    have hpw : p (FreeGroup.map Sum.inl (Port.SurfaceWord.orientableWord g)) = 1 := by
      rw [← MonoidHom.comp_apply, show p.comp (FreeGroup.map Sum.inl) = 1 by ext a; simp [p]]
      rfl
    have h2 : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
    obtain ⟨Ψ, hΨι, -⟩ := hext (((p.comp cap).comp Φ.toMonoidHom).comp rU) 1 (by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, cp, cm, hc₀, hc₁, map_mul,
        map_inv, map_zpow, hp₀, hp₁, hpw, one_mul, inv_one, mul_one]
      simp [p, h2, mul_comm (p (cap c₀)), mul_comm (p (cap c₁))])
    have hΨi : ∀ a, Ψ (i a) = p (cap (Φ a)) := fun a => by
      rw [← hιj, ← MonoidHom.comp_apply Ψ ι, hΨι]
      simp [hrjW]
    obtain ⟨χ, hχ, hred⟩ :=
      S.exists_int_lift_tubedAt l hT hTb _ Ψ (hKle Ψ p hΨi)
    let s : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* Multiplicative ℤ :=
      (χ.comp i).comp Φ.symm.toMonoidHom
    have hs : ∀ jj : Fin m, (jj : ℕ) ≠ 0 → s (FreeGroup.of (Sum.inr jj)) = 1 := fun jj hjj => by
      obtain ⟨δ, y, hy, hΦy⟩ := hΦ jj.castSucc
      have hmem : l + 2 * S.num - (jj.castSucc : Fin (m + 1)) ∈ S.otherCircles l :=
        ⟨fun h => hjj (by simpa using congrArg Fin.val ((S.index_cases hm jj.castSucc).1.1 h)),
          fun h => (Fin.castSucc_lt_last jj).ne ((S.index_cases hm jj.castSucc).2.1 h)⟩
      have h1 : χ (i y) = 1 := MonoidHom.mem_ker.1 (hχ (S.map_circleKernel_le l _ x
        (S.mem_circleKernel_of_representsLoop hmem _ (fun u => rfl) hy)))
      rw [← Φ.symm_apply_apply y, hΦy, peripheralWord_castSucc] at h1
      rcases Int.units_eq_one_or δ with rfl | rfl <;> simpa [s] using h1
    have hsw : s (FreeGroup.map Sum.inl (surfaceRelator g)) = 1 := by
      rw [surfaceRelator, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hy
      simp only [Function.comp_apply, map_mul, map_inv]
      rw [mul_comm (s _) (s _), mul_inv_cancel_right, mul_inv_cancel]
    have hslast : s (peripheralWord g m (Fin.last m)) = (s (peripheralWord g m 0))⁻¹ := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
      rw [peripheralWord_last, map_inv, map_mul, hsw, one_mul, map_list_prod, List.map_ofFn,
        List.ofFn_succ, List.prod_cons, List.prod_eq_one (l := List.ofFn _) (by
          simp only [List.mem_ofFn, Function.comp_apply]
          rintro _ ⟨a, rfl⟩
          exact hs _ (by simp)), mul_one]
      rw [show (0 : Fin (m'.succ + 1)) = (0 : Fin m'.succ).castSucc from rfl,
        peripheralWord_castSucc]
      rfl
    have hsT : ∀ a, χ (i a) = s (Φ a) := fun a => by simp [s]
    have hrel := congrArg χ hvrel
    rw [map_mul, map_mul, map_inv, mul_comm (χ v), mul_inv_cancel_right, ← hjrU cp, ← hjrU cm,
      hιj, hιj, hsT, hsT, hc₀, hc₁, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_comm (s c₀), mul_inv_cancel_right, mul_comm (s c₁), mul_inv_cancel_right, map_zpow,
      map_zpow, hslast] at hrel
    have hs0 : s (peripheralWord g m 0) = 1 := by
      generalize s (peripheralWord g m 0) = z at hrel
      have hz : z = z⁻¹ := by
        rcases Int.units_eq_one_or e₁ with rfl | rfl <;> simp at hrel <;>
          first | exact hrel | exact hrel.symm
      have := congrArg Multiplicative.toAdd hz
      rw [toAdd_inv] at this
      exact Multiplicative.toAdd.injective (show z.toAdd = 0 by omega)
    have hΨ0 := DFunLike.congr_fun hred (i (Φ.symm (peripheralWord g m 0)))
    rw [MonoidHom.comp_apply, hsT, MulEquiv.apply_symm_apply, hs0, map_one, hΨi,
      MulEquiv.apply_symm_apply, hp₀] at hΨ0
    simp [p] at hΨ0
    exact absurd hΨ0 (by decide)
  -- the generators
  set w := Port.SurfaceWord.orientableWord g
  let d : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →*
      FundamentalGroup (S.tubedAt l) (S.intoTubed l x) := i.comp Φ.symm.toMonoidHom
  let θ₀ := i.comp (Φ.symm.toMonoidHom.comp (pairHom g hm0))
  let t := (d c₁)⁻¹ * v * d c₀
  let θ : FreeGroup ((Fin g × Fin 2) ⊕ Fin 2) →*
      FundamentalGroup (S.tubedAt l) (S.intoTubed l x) :=
    FreeGroup.lift (Sum.elim (fun a => θ₀ (FreeGroup.of (Sum.inl a)))
      ![θ₀ (FreeGroup.of (Sum.inr ())), t])
  have hθ : θ.comp offCircle = θ₀ := FreeGroup.ext_hom _ _ fun a => by
    rcases a with a | u <;> simp [θ]
  let q := PresentedGroup.mk {tubedRelator w}
  have hq : q (tubedRelator w) = 1 := PresentedGroup.one_of_mem rfl
  -- to the presented group
  let T : PresentedGroup {tubedRelator w} := q (tubeGen _)
  let C := q (circleGen _)
  let W := q (FreeGroup.map Sum.inl w)
  have hWC : T * C * T⁻¹ = W * C := by
    have h := hq
    simp only [tubedRelator, map_mul, map_commutatorElement, mul_eq_one_iff_eq_inv,
      commutatorElement_inv] at h
    show T * C * T⁻¹ = W * C
    simp only [W, T, C, h, commutatorElement_def]
    group
  let f : FreeGroup ((Fin g × Fin 2) ⊕ Unit) →* PresentedGroup {tubedRelator w} := q.comp offCircle
  have hfc : f (FreeGroup.of (Sum.inr ())) = C := by simp [f, C]
  have hfw : f (FreeGroup.map Sum.inl w) = W := by simp [f, W, offCircle_map_inl]
  obtain ⟨Ψ, hΨι, hΨv⟩ := hext (((f.comp cap).comp Φ.toMonoidHom).comp rU)
    (f (cap c₁) * T * (f (cap c₀))⁻¹) (by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, cp, cm, hc₀, hc₁, map_mul,
        map_inv, map_zpow, hp₀, hp₁, hfc, hfw, Units.val_neg]
      rw [← map_inv f, ← map_inv f] at *
      have hz : T * C ^ (e₀ : ℤ) * T⁻¹ = (W * C) ^ (e₀ : ℤ) := by rw [← conj_zpow, hWC]
      simp only [map_inv, zpow_neg, inv_zpow, inv_inv]
      rw [← hz]
      group)
  have hΨi : ∀ a, Ψ (i a) = f (cap (Φ a)) := fun a => by
    rw [← hιj, ← MonoidHom.comp_apply Ψ ι, hΨι]
    simp [hrjW]
  have hΨθ : Ψ.comp θ = q := FreeGroup.ext_hom _ _ fun a => by
    have hcapθ : ∀ b, cap (pairHom g hm0 b) = b := fun b =>
      DFunLike.congr_fun (cappedHom_comp_pairHom hm0) b
    rcases a with a | k
    · simp [θ, θ₀, hΨi, hcapθ, f]
    · fin_cases k
      · simp [θ, θ₀, hΨi, hcapθ, f]
      · simp only [θ, MonoidHom.comp_apply, FreeGroup.lift_apply_of, Sum.elim_inr]
        show Ψ t = _
        simp only [t, d, map_mul, map_inv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hΨi,
          MulEquiv.apply_symm_apply, hΨv]
        show _ = T
        group
  have hKΨ : K ≤ Ψ.ker := hKle Ψ f hΨi
  -- and back
  have hmidK : ∀ jj : Fin m, (jj : ℕ) ≠ 0 →
      i (Φ.symm (FreeGroup.of (Sum.inr jj))) ∈ K := fun jj hjj => by
    obtain ⟨δ, y, hy, hΦy⟩ := hΦ jj.castSucc
    have hmem : l + 2 * S.num - (jj.castSucc : Fin (m + 1)) ∈ S.otherCircles l :=
      ⟨fun h => hjj (by simpa using congrArg Fin.val ((S.index_cases hm jj.castSucc).1.1 h)),
        fun h => (Fin.castSucc_lt_last jj).ne ((S.index_cases hm jj.castSucc).2.1 h)⟩
    have h1 : i y ∈ K := S.map_circleKernel_le l _ x
      (S.mem_circleKernel_of_representsLoop hmem _ (fun u => rfl) hy)
    rw [← Φ.symm_apply_apply y, hΦy, peripheralWord_castSucc] at h1
    rcases Int.units_eq_one_or δ with rfl | rfl <;> simpa using h1
  let pr : FundamentalGroup (S.tubedAt l) (S.intoTubed l x) →* _ := QuotientGroup.mk' K
  have hpr : pr.comp d = (pr.comp θ₀).comp cap := FreeGroup.ext_hom _ _ fun a => by
    rcases a with a | jj
    · simp [d, θ₀, hcap, cappedHom, pairHom]
    · by_cases hjj : (jj : ℕ) = 0
      · simp [d, θ₀, hcap, cappedHom, pairHom, show jj = ⟨0, hm0⟩ from Fin.ext hjj]
      · simp only [MonoidHom.comp_apply, hcap, cappedHom, FreeGroup.lift_apply_of, Sum.elim_inr,
          if_neg hjj, map_one]
        exact (QuotientGroup.eq_one_iff _).2 (hmidK jj hjj)
  have hprd : ∀ a, pr (d a) = pr (θ₀ (cap a)) := fun a => DFunLike.congr_fun hpr a
  have hθrel : θ (tubedRelator w) ∈ K := by
    have hd : ∀ a, d (Φ a) = i a := fun a => by simp [d]
    have h0 : pr (ι cp) = pr (θ₀ (cap c₀)) * pr (θ₀ (FreeGroup.of (Sum.inr ()))) ^ (e₀ : ℤ) *
        (pr (θ₀ (cap c₀)))⁻¹ := by
      rw [← hjrU cp, hιj, ← hd, hprd, hc₀]
      simp only [map_mul, map_inv, map_zpow, hp₀]
    have h1 : pr (ι cm) = pr (θ₀ (cap c₁)) *
        (pr (θ₀ (FreeGroup.map Sum.inl w)) * pr (θ₀ (FreeGroup.of (Sum.inr ())))) ^ (e₀ : ℤ) *
        (pr (θ₀ (cap c₁)))⁻¹ := by
      rw [← hjrU cm, hιj, ← hd, hprd, hc₁]
      simp only [map_mul, map_inv, map_zpow, hp₁, Units.val_neg, zpow_neg, inv_zpow, inv_inv]
    set P := pr (θ₀ (FreeGroup.of (Sum.inr ())))
    set R := pr (θ₀ (FreeGroup.map Sum.inl w))
    have h := congrArg pr hvrel
    rw [map_mul, map_mul, map_inv, h0, h1] at h
    have ht : pr t = (pr (θ₀ (cap c₁)))⁻¹ * pr v * pr (θ₀ (cap c₀)) := by
      simp only [t, map_mul, map_inv, hprd]
    have h' : pr t * P ^ (e₀ : ℤ) * (pr t)⁻¹ = (R * P) ^ (e₀ : ℤ) := by
      rw [ht]
      calc _ = (pr (θ₀ (cap c₁)))⁻¹ * (pr v * (pr (θ₀ (cap c₀)) * P ^ (e₀ : ℤ) *
            (pr (θ₀ (cap c₀)))⁻¹) * (pr v)⁻¹) * pr (θ₀ (cap c₁)) := by group
        _ = _ := by rw [h]; group
    rw [← conj_zpow] at h'
    have h'' : pr t * P * (pr t)⁻¹ = R * P := by
      have := congrArg (fun z => z ^ (e₀ : ℤ)) h'
      simpa only [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
        using this
    refine (QuotientGroup.eq_one_iff _).1 (show pr (θ (tubedRelator w)) = 1 from ?_)
    have hθw : θ (FreeGroup.map Sum.inl w) = θ₀ (FreeGroup.map Sum.inl w) := by
      rw [← hθ, MonoidHom.comp_apply, offCircle_map_inl]
    have hθc : θ (circleGen _) = θ₀ (FreeGroup.of (Sum.inr ())) := by simp [θ]
    have hθt : θ (tubeGen _) = t := by simp [θ]
    rw [tubedRelator, map_mul, map_commutatorElement, hθw, hθc, hθt, map_mul,
      map_commutatorElement, commutatorElement_def]
    show R * (P * pr t * P⁻¹ * (pr t)⁻¹) = 1
    rw [show R * (P * pr t * P⁻¹ * (pr t)⁻¹) = (R * P) * (pr t * P * (pr t)⁻¹)⁻¹ by group, h'',
      mul_inv_cancel]
  let back : PresentedGroup {tubedRelator w} →* _ :=
    PresentedGroup.toGroup (f := fun a => pr (θ (FreeGroup.of a))) (rels := {tubedRelator w})
      (by
        rintro _ rfl
        rw [show FreeGroup.lift (fun a => pr (θ (FreeGroup.of a))) = pr.comp θ from
          FreeGroup.ext_hom _ _ fun a => by simp]
        exact (QuotientGroup.eq_one_iff _).2 hθrel)
  have hback : ∀ a, back (q a) = pr (θ a) := fun a =>
    DFunLike.congr_fun (FreeGroup.ext_hom (back.comp q) (pr.comp θ) fun b =>
      show back (PresentedGroup.of b) = _ from PresentedGroup.toGroup.of _) a
  have hbf : ∀ a, back (f a) = pr (θ₀ a) := fun a => by
    show back (q (offCircle a)) = _
    rw [hback, ← MonoidHom.comp_apply θ, hθ]
  have hid : back.comp Ψ = pr := by
    refine monoidHom_ext_of_collar hΦc hU hUc hcut ip im hip him δp δm
      (MonoidHom.ext fun a => ?_) ?_
    · show back ((Ψ.comp ι) a) = pr (ι a)
      rw [hΨι]
      show back (f (cap (Φ (rU a)))) = pr (ι a)
      rw [hbf, ← hprd, ← hjrU a, hιj, hjrU]
      simp [d]
    · show back (Ψ v) = pr v
      rw [hΨv, map_mul, map_mul, map_inv, hbf, hbf, ← hprd, ← hprd]
      show _ * back (q (tubeGen _)) * _ = _
      rw [hback, show θ (tubeGen _) = t by simp [θ]]
      simp only [t, map_mul, map_inv]
      group
  refine ⟨θ, hθ, le_antisymm (fun a ha => ?_) ?_, eq_top_iff.2 fun a _ => ?_⟩
  · have h : Ψ (θ a) = 1 := hKΨ ha
    rw [← MonoidHom.comp_apply, hΨθ] at h
    exact PresentedGroup.mk_eq_one_iff.1 h
  · exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hθrel)
  · obtain ⟨b, hb⟩ := PresentedGroup.mk_surjective _ (Ψ a)
    have h : pr a = pr (θ b) := by
      rw [← hback, show q b = Ψ a from hb, ← MonoidHom.comp_apply, hid]
    obtain ⟨k, hk, hka⟩ := (QuotientGroup.mk'_eq_mk' K).1 h.symm
    rw [← hka]
    exact mul_mem (Subgroup.mem_sup_left ⟨b, rfl⟩) (Subgroup.mem_sup_right hk)

end CyclicSurgery.Split

end
