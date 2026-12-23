import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Bridge.Proofs.Knot.Movie.Exist.Part
import Canon.Lemmas.Knot.Cobordism.TimeChange

/-!
# Cobordisms with the same surface

Two link cobordisms, the ends of which may be parametrized differently, are compared by their
positive frames in the slab. A cobordism may be given another pair of forms of the same sign, or
other parametrizations of its ends; this changes neither its surface nor its isotopy class.

## Main definitions

* `Knot.LinkCobordism.SameFrames`.

## Main results

* `Knot.LinkCobordism.SameFrames.isotopicB`: between the same links it is an isotopy.
* `Knot.LinkCobordism.exists_sameFrames_of_isSliceAt`: another parametrization of the ends.
* `Knot.LinkCobordism.SameFrames.exists_isotopicB`: isotopies follow.
* `Knot.LinkCobordism.SameFrames.stack`: stacks follow.
* `Knot.IsPieceOn.isPositiveFrame_toSlab_iff`: the frames of a piece.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Knot

open Canon (SpaceTime tangentSpan)

/-- The value of the pair of forms of a collar over a multiple of a vector. -/
theorem wedge_collarCoframe_smul (k : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (u w : SpaceTime) :
    wedge (collarCoframe (k • v)) u w = k * wedge (collarCoframe v) u w := by
  simp [wedge, collarCoframe]
  ring

namespace Link

variable {n m : ℕ} {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {t : ℝ}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Two links that are one slice of a cobordism have the same points. -/
theorem carrier_eq_of_isSliceAt (h : T.IsSliceAt t L.toPeriodOne)
    (h' : T.IsSliceAt t M.toPeriodOne) : M.carrier = L.carrier := by
  rw [← image_toPeriodOne, ← image_toPeriodOne]
  exact h'.1.symm.trans h.1

/-- Two links that are one slice of a cobordism run through each point the same way. -/
theorem exists_pos_smul_velocityAt (h : T.IsSliceAt t L.toPeriodOne)
    (h' : T.IsSliceAt t M.toPeriodOne) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.carrier) :
    ∃ k : ℝ, 0 < k ∧ M.velocityAt x = k • L.velocityAt x := by
  obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1 (carrier_eq_of_isSliceAt h h' ▸ hx : x ∈ M.carrier)
  obtain ⟨i, r, hr⟩ := Set.mem_iUnion.1 hx
  have hc : 2 * Real.pi ≠ 0 := by positivity
  obtain ⟨k, hk, hd⟩ := h.exists_pos_smul h' (i := i) (j := j) (r := r / (2 * Real.pi))
    (s := s / (2 * Real.pi)) (by
      simp only [toPeriodOne_curve, mul_div_cancel₀ _ hc]
      rw [hs, hr])
  refine ⟨k, hk, ?_⟩
  rw [show deriv (M.toPeriodOne.curve j) (s / (2 * Real.pi)) = (2 * Real.pi) • deriv (M j) s by
      rw [show M.toPeriodOne.curve j = fun t => M j (2 * Real.pi * t) from rfl,
        deriv_curve_comp_const_mul, mul_div_cancel₀ _ hc],
    show deriv (L.toPeriodOne.curve i) (r / (2 * Real.pi)) = (2 * Real.pi) • deriv (L i) r by
      rw [show L.toPeriodOne.curve i = fun t => L i (2 * Real.pi * t) from rfl,
        deriv_curve_comp_const_mul, mul_div_cancel₀ _ hc],
    smul_comm k] at hd
  nth_rw 1 [← hs]
  rw [← hr, M.velocityAt_apply, L.velocityAt_apply]
  exact smul_right_injective _ hc hd

end Link

namespace LinkCobordism

variable {n₀ n₁ n₂ m₀ m₁ m₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
  {M₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₀}
  {M₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₁}
  {M₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₂}
  {S : LinkCobordism L₀ L₁} {T : LinkCobordism M₀ M₁}

/-- Two cobordisms, the ends of which may be parametrized differently, have the same positive
frames in the slab, so the same oriented surface. -/
def SameFrames (S : LinkCobordism L₀ L₁) (T : LinkCobordism M₀ M₁) : Prop :=
  ∀ p u v, S.toSlab.IsPositiveFrame p u v ↔ T.toSlab.IsPositiveFrame p u v

/-- The cylinders beyond the ends repeat the ends. -/
theorem mem_carrier_iff_clamp (S : LinkCobordism L₀ L₁) (p : SpaceTime) :
    p ∈ S.carrier ↔ (p.1, max 0 (min 1 p.2)) ∈ S.surface := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨ε', hε', ht⟩ := S.top'
  have hI : 0 ≤ max 0 (min 1 p.2) ∧ max 0 (min 1 p.2) ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  show _ ↔ _ ∧ _
  rw [Set.mem_ofPred_eq, and_iff_left hI]
  rcases lt_trichotomy p.2 0 with h | h | h
  · rw [min_eq_right (by linarith), max_eq_left h.le]
    exact ((hb p.2 (by linarith)).1 p.1).trans ((hb 0 hε).1 p.1).symm
  · simp [← h]
  · rcases le_or_gt p.2 1 with h1 | h1
    · rw [min_eq_right h1, max_eq_right h.le]
    · rw [min_eq_left h1.le, max_eq_right zero_le_one]
      exact ((ht p.2 (by linarith)).1 p.1).trans ((ht 1 (by linarith)).1 p.1).symm

namespace SameFrames

theorem refl (S : LinkCobordism L₀ L₁) : SameFrames S S := fun _ _ _ => Iff.rfl

theorem symm (h : SameFrames S T) : SameFrames T S := fun p u v => (h p u v).symm

theorem trans {k₀ k₁ : ℕ} {K₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k₀}
    {K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k₁}
    {U : LinkCobordism K₀ K₁} (h : SameFrames S T) (h' : SameFrames T U) : SameFrames S U :=
  fun p u v => (h p u v).trans (h' p u v)

theorem surface_eq (h : SameFrames S T) : S.surface = T.surface := by
  ext p
  rw [← carrier_toSlab, ← carrier_toSlab]
  simp only [Canon.LinkCobordism.mem_carrier_iff_exists_frame]
  exact exists₂_congr fun u v => h p u v

theorem carrier_eq (h : SameFrames S T) : S.carrier = T.carrier := by
  ext p
  rw [mem_carrier_iff_clamp, mem_carrier_iff_clamp, h.surface_eq]

theorem isSliceAt_iff (h : SameFrames S T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {L : Canon.Link} :
    S.toSlab.IsSliceAt t L ↔ T.toSlab.IsSliceAt t L :=
  Canon.LinkCobordism.isSliceAt_congr (fun p u v _ => h p u v) ht

/-- Positive parametrizations are shared. -/
theorem isPositiveChart (h : SameFrames S T) {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime}
    (hφ : IsPositiveChart S.carrier S.coframe V φ) :
    IsPositiveChart T.carrier T.coframe V φ := by
  refine ⟨hφ.isOpen, hφ.contDiffOn, hφ.injOn, ?_, fun q hq => ?_⟩
  · rw [← h.carrier_eq]
    exact fun V' hV' ho => hφ.exists_isOpen_image hV' ho
  have hp : φ q ∈ S.carrier := hφ.mapsTo hq
  have hpT : φ q ∈ T.carrier := h.carrier_eq ▸ hp
  have hw := hφ.wedge_pos hq
  have hslab : φ q ∈ S.surface → 0 < wedge (T.coframe (φ q))
      (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := fun hs =>
    ((h (φ q) _ _).1 ((S.isPositiveFrame_toSlab_iff hφ hq hs).2
      ⟨(0, 1), (1, 0), rfl, rfl, by norm_num⟩)).2.2.2
  rcases lt_or_ge (φ q).2 0 with h0 | h0
  · obtain ⟨εS, hεS, hbS⟩ := S.bottom'
    obtain ⟨εT, hεT, hbT⟩ := T.bottom'
    obtain ⟨i, r, hr⟩ := mem_iUnion.1 (((hbS (φ q).2 (by linarith)).1 (φ q).1).1 hp)
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 (((hbT (φ q).2 (by linarith)).1 (φ q).1).1 hpT)
    have eS := (hbS (φ q).2 (by linarith)).2 i r
    have eT := (hbT (φ q).2 (by linarith)).2 j s
    rw [hr, Prod.mk.eta, ← L₀.velocityAt_apply, hr] at eS
    rw [hs, Prod.mk.eta, ← M₀.velocityAt_apply, hs] at eT
    obtain ⟨k, hk, hkv⟩ := Link.exists_pos_smul_velocityAt S.toSlab.slice_zero
      ((h.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).2 T.toSlab.slice_zero) (mem_iUnion.2 ⟨i, r, hr⟩)
    rw [eT, hkv, wedge_collarCoframe_smul]
    rw [eS] at hw
    exact mul_pos hk hw
  rcases le_or_gt (φ q).2 1 with h1 | h1
  · exact hslab ⟨hp, h0, h1⟩
  · obtain ⟨εS, hεS, hbS⟩ := S.top'
    obtain ⟨εT, hεT, hbT⟩ := T.top'
    obtain ⟨i, r, hr⟩ := mem_iUnion.1 (((hbS (φ q).2 (by linarith)).1 (φ q).1).1 hp)
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 (((hbT (φ q).2 (by linarith)).1 (φ q).1).1 hpT)
    have eS := (hbS (φ q).2 (by linarith)).2 i r
    have eT := (hbT (φ q).2 (by linarith)).2 j s
    rw [hr, Prod.mk.eta, ← L₁.velocityAt_apply, hr] at eS
    rw [hs, Prod.mk.eta, ← M₁.velocityAt_apply, hs] at eT
    obtain ⟨k, hk, hkv⟩ := Link.exists_pos_smul_velocityAt S.toSlab.slice_one
      ((h.isSliceAt_iff ⟨zero_le_one, le_rfl⟩).2 T.toSlab.slice_one) (mem_iUnion.2 ⟨i, r, hr⟩)
    rw [eT, hkv, wedge_collarCoframe_smul]
    rw [eS] at hw
    exact mul_pos hk hw

/-- Cobordisms between the same links with the same frames are isotopic. -/
theorem isotopicB {S T : LinkCobordism L₀ L₁} (h : SameFrames S T) : S.IsotopicB T :=
  ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    (image_id _).trans h.carrier_eq, fun _ _ hφ => h.isPositiveChart hφ⟩

end SameFrames

/-- Two isotopies are carried out one after the other. -/
theorem IsotopicB.comp {S T U : LinkCobordism L₀ L₁} (h : S.IsotopicB T) (h' : T.IsotopicB U) :
    S.IsotopicB U := by
  obtain ⟨ψ, hψ, h0, hfix, himg, hch⟩ := h
  obtain ⟨χ, hχ, h0', hfix', himg', hch'⟩ := h'
  refine ⟨fun u => (ψ u).trans (χ u), hχ.comp (contDiff_fst.prodMk hψ), fun p => ?_,
    fun u p hp => ?_, ?_, fun V φ hφ => hch' V _ (hch V φ hφ)⟩
  · show χ 0 (ψ 0 p) = p
    rw [h0, h0']
  · show χ u (ψ u p) = p
    rw [hfix u p hp, hfix' u p hp]
  · show (fun p => χ 1 (ψ 1 p)) '' S.carrier = _
    rw [← himg', ← himg, image_image]

/-- A pair of forms that is positive on the positive parametrizations and that of collars near the
ends gives a cobordism with the same frames. -/
theorem exists_sameFrames (S : LinkCobordism L₀ L₁)
    (c : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ))
    (hb : ∃ ε > 0, IsCollarOn S.carrier c (Iio ε) M₀)
    (ht : ∃ ε > 0, IsCollarOn S.carrier c (Ioi (1 - ε)) M₁)
    (hc : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      ∀ q ∈ V, 0 < wedge (c (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1))) :
    ∃ T : LinkCobordism M₀ M₁, T.carrier = S.carrier ∧ T.coframe = c ∧ SameFrames S T := by
  have hch : ∀ {V φ}, IsPositiveChart S.carrier S.coframe V φ →
      IsPositiveChart S.carrier c V φ := fun {V φ} hφ =>
    ⟨hφ.isOpen, hφ.contDiffOn, hφ.injOn, fun _ hV' ho => hφ.exists_isOpen_image hV' ho,
      hc V φ hφ⟩
  let T : LinkCobordism M₀ M₁ :=
    { carrier := S.carrier
      coframe := c
      exists_chart' := fun p hp =>
        let ⟨V, φ, hφ, hpV⟩ := S.exists_chart' p hp
        ⟨V, φ, hch hφ, hpV⟩
      isCompact' := S.isCompact'
      bottom' := hb
      top' := ht }
  refine ⟨T, rfl, rfl, fun p u v => ?_⟩
  by_cases hp : p ∈ S.surface
  · obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp.1
    rw [S.isPositiveFrame_toSlab_iff hφ hq hp, T.isPositiveFrame_toSlab_iff (hch hφ) hq hp]
  · exact iff_of_false (fun hu => hp hu.1) fun hu => hp hu.1

/-- The ends of a cobordism may be parametrized as any links that are its slices there. -/
theorem exists_sameFrames_of_isSliceAt (S : LinkCobordism L₀ L₁)
    (h₀ : S.toSlab.IsSliceAt 0 M₀.toPeriodOne) (h₁ : S.toSlab.IsSliceAt 1 M₁.toPeriodOne) :
    ∃ T : LinkCobordism M₀ M₁, SameFrames S T := by
  obtain ⟨ε₀, hε₀, hb⟩ := S.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, ht⟩ := S.exists_isCollarOn_top
  let ε := min (1 / 2) (min ε₀ ε₁)
  have hε : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεb : ε ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hεt : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_right _ _)
  classical
  let c : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ) := fun p =>
    if p.2 < ε then collarCoframe (M₀.velocityAt p.1)
    else if 1 - ε < p.2 then collarCoframe (M₁.velocityAt p.1) else S.coframe p
  obtain ⟨T, -, -, hT⟩ := S.exists_sameFrames (M₀ := M₀) (M₁ := M₁) c
    ⟨ε, hε, fun t (hts : t < ε) => ⟨fun x => by
        rw [(hb t (hts.trans_le hεb)).1,
          Link.carrier_eq_of_isSliceAt S.toSlab.slice_zero h₀],
      fun i s => by simp [c, hts, M₀.velocityAt_apply]⟩⟩
    ⟨ε, hε, fun t (hts : 1 - ε < t) => ⟨fun x => by
        rw [(ht t (show 1 - ε₁ < t by linarith)).1,
          Link.carrier_eq_of_isSliceAt S.toSlab.slice_one h₁],
      fun i s => by
        simp [c, hts, show ¬ t < ε by linarith, M₁.velocityAt_apply]⟩⟩
    fun V φ hφ q hq => by
      have hw := hφ.wedge_pos hq
      have hp := hφ.mapsTo hq
      simp only [c]
      split_ifs with h0 h1
      · obtain ⟨i, r, hr⟩ := mem_iUnion.1 (((hb _ (h0.trans_le hεb)).1 (φ q).1).1 hp)
        obtain ⟨k, hk, hkv⟩ := Link.exists_pos_smul_velocityAt S.toSlab.slice_zero h₀
          (mem_iUnion.2 ⟨i, r, hr⟩)
        have e := (hb _ (h0.trans_le hεb)).2 i r
        rw [hr, Prod.mk.eta, ← L₀.velocityAt_apply, hr] at e
        rw [hkv, wedge_collarCoframe_smul]
        exact mul_pos hk (e ▸ hw)
      · have h1' : (φ q).2 ∈ Ioi (1 - ε₁) := show 1 - ε₁ < (φ q).2 by linarith
        obtain ⟨i, r, hr⟩ := mem_iUnion.1 (((ht _ h1').1 (φ q).1).1 hp)
        obtain ⟨k, hk, hkv⟩ := Link.exists_pos_smul_velocityAt S.toSlab.slice_one h₁
          (mem_iUnion.2 ⟨i, r, hr⟩)
        have e := (ht _ h1').2 i r
        rw [hr, Prod.mk.eta, ← L₁.velocityAt_apply, hr] at e
        rw [hkv, wedge_collarCoframe_smul]
        exact mul_pos hk (e ▸ hw)
      · exact hw
  exact ⟨T, hT⟩

/-- An isotopy is one of every cobordism with the same frames. -/
theorem SameFrames.exists_isotopicB (h : SameFrames S T) {S' : LinkCobordism L₀ L₁}
    (hS : S.IsotopicB S') : ∃ T' : LinkCobordism M₀ M₁, SameFrames S' T' ∧ T.IsotopicB T' := by
  obtain ⟨T', hT'⟩ := S'.exists_sameFrames_of_isSliceAt
    (Canon.LinkCobordism.IsSliceAt.transfer S.toSlab.slice_zero
        ((h.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).2 T.toSlab.slice_zero)
      S'.toSlab.slice_zero)
    (Canon.LinkCobordism.IsSliceAt.transfer S.toSlab.slice_one
        ((h.isSliceAt_iff ⟨zero_le_one, le_rfl⟩).2 T.toSlab.slice_one)
      S'.toSlab.slice_one)
  obtain ⟨ψ, hψ, h0, hfix, himg, hch⟩ := hS
  exact ⟨T', hT', ψ, hψ, h0, hfix, by rw [← h.carrier_eq, himg, hT'.carrier_eq],
    fun V φ hφ => hT'.isPositiveChart (hch V φ (h.symm.isPositiveChart hφ))⟩

end LinkCobordism

namespace IsPieceOn

variable {n₀ n₁ m₀ m₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {M₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₀}
  {M₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₁}
  {X : LinkCobordism M₀ M₁} {S : LinkCobordism L₀ L₁} {m k : ℝ} {I : Set ℝ}

/-- Where both are collars over one link a piece goes on. -/
theorem union_collar (h : IsPieceOn X.carrier X.coframe I S m k) (hm : m ≠ 0) {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {J J' : Set ℝ}
    (hX : IsCollarOn X.carrier X.coframe J L) (hS : IsCollarOn S.carrier S.coframe J' L)
    (hJ : ∀ t ∈ J, m * t + k ∈ J') : IsPieceOn X.carrier X.coframe (I ∪ J) S m k := by
  rintro t (ht | ht) x
  · exact h t ht x
  refine ⟨((hX t ht).1 x).trans ((hS _ (hJ t ht)).1 x).symm, fun hx => ?_⟩
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 (((hX t ht).1 x).1 hx)
  rw [(hX t ht).2 i s, (hS _ (hJ t ht)).2 i s, rescaleCoframe_collarCoframe hm]

/-- The positive frames of a piece are those of the cobordism at the stretched times. -/
theorem isPositiveFrame_toSlab_iff (h : IsPieceOn X.carrier X.coframe I S m k) (hI : IsOpen I)
    (hm : 0 < m) {p : SpaceTime} (hp : p.2 ∈ I) (hp1 : p.2 ∈ Icc (0 : ℝ) 1)
    (hp2 : m * p.2 + k ∈ Icc (0 : ℝ) 1) (u v : SpaceTime) :
    X.toSlab.IsPositiveFrame p u v ↔
      S.toSlab.IsPositiveFrame (p.1, m * p.2 + k) (u.1, m * u.2) (v.1, m * v.2) := by
  have hm0 : m ≠ 0 := hm.ne'
  by_cases hpX : p ∈ X.carrier
  swap
  · exact iff_of_false (fun hu => hpX hu.1.1)
      fun hu => hpX (((h p.2 hp p.1).1).2 hu.1.1)
  have hS : (p.1, m * p.2 + k) ∈ S.carrier := ((h p.2 hp p.1).1).1 hpX
  obtain ⟨V₀, φ₀, hφ₀, q, hq, hqp⟩ := S.exists_chart' _ hS
  have hVo : IsOpen (V₀ ∩ (fun q => ((φ₀ q).2 - k) / m) ⁻¹' I) :=
    (((continuous_snd.comp_continuousOn hφ₀.contDiffOn.continuousOn).sub
      continuousOn_const).div_const m).isOpen_inter_preimage hφ₀.isOpen hI
  have hφ₁ := hφ₀.mono inter_subset_left hVo
  have hqV : q ∈ V₀ ∩ (fun q => ((φ₀ q).2 - k) / m) ⁻¹' I := ⟨hq, by
    show ((φ₀ q).2 - k) / m ∈ I
    rw [hqp, affine_cancel_left hm0]
    exact hp⟩
  have hψ := h.isPositiveChart hI hm hφ₁ fun r hr => hr.2
  have hψq : ((timeAffine m k hm0).symm ∘ φ₀) q = p := by
    show (timeAffine m k hm0).symm (φ₀ q) = p
    rw [hqp]
    exact Prod.ext rfl (affine_cancel_left hm0 k p.2)
  have hd : ∀ z, fderiv ℝ ((timeAffine m k hm0).symm ∘ φ₀) q z =
      timeScale m⁻¹ (fderiv ℝ φ₀ q z) := fun z => by
    rw [fderiv_comp q ((contDiff_timeAffine_symm m k hm0).differentiable (by simp) _)
      (hφ₁.differentiableAt hqV), fderiv_timeAffine_symm]
    rfl
  have hscale : ∀ u w : SpaceTime, u = timeScale m⁻¹ w ↔ (u.1, m * u.2) = w := fun u w => by
    constructor <;> rintro rfl
    · simp [hm0]
    · simp [hm0]
  have e1 := X.isPositiveFrame_toSlab_iff hψ hqV (hψq.symm ▸ ⟨hpX, hp1⟩) (u := u) (v := v)
  have e2 := S.isPositiveFrame_toSlab_iff hφ₀ hq (hqp.symm ▸ ⟨hS, hp2⟩)
    (u := (u.1, m * u.2)) (v := (v.1, m * v.2))
  rw [hψq] at e1
  rw [hqp] at e2
  simp only [hd, hscale] at e1
  exact e1.trans e2.symm

/-- A piece over the whole unit interval is a part. -/
theorem isPart_toSlab {a b : ℝ} (h : IsPieceOn X.carrier X.coframe I S (b - a) a) (hI : IsOpen I)
    (hsub : Icc (0 : ℝ) 1 ⊆ I) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    X.toSlab.IsPart S.toSlab a b := fun p u v hp => by
  have := Canon.LinkCobordism.IsPart.mem_Icc_of_mem_Icc hab.le hp
  refine (h.isPositiveFrame_toSlab_iff hI (sub_pos.2 hab) (hsub hp) hp ?_ u v).trans ?_
  · rw [mul_comm, add_comm]
    exact ⟨ha.trans this.1, this.2.trans hb⟩
  · rw [mul_comm (b - a) p.2, add_comm _ a]

end IsPieceOn

namespace LinkCobordism

variable {n₀ n₁ n₂ m₀ m₁ m₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
  {M₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₀}
  {M₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₁}
  {M₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₂}

/-- The frames of a stack in its lower half. -/
theorem isPositiveFrame_stack_left (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂)
    {p : SpaceTime} (hp : p.2 ∈ Icc (0 : ℝ) (1 / 2)) (u v : SpaceTime) :
    (S.stack S').toSlab.IsPositiveFrame p u v ↔
      S.toSlab.IsPositiveFrame (p.1, 2 * p.2) (u.1, 2 * u.2) (v.1, 2 * v.2) := by
  obtain ⟨ε, hε, ht⟩ := S.exists_isCollarOn_top
  obtain ⟨η, hη, hmid⟩ := exists_isCollarOn_stack_middle S S'
  have h := ((stack_isPieceOn_left S S').mono Iio_subset_Iic_self).union_collar two_ne_zero
    (J := Ioo (1 / 2 - min η (ε / 2)) (1 / 2 + min η (ε / 2)))
    (fun t ht => hmid t ⟨by linarith [ht.1, min_le_left η (ε / 2)],
      by linarith [ht.2, min_le_left η (ε / 2)]⟩) ht
    fun t ht => show 1 - ε < 2 * t + 0 by linarith [ht.1, min_le_right η (ε / 2)]
  have hδ : 0 < min η (ε / 2) := lt_min hη (half_pos hε)
  simpa using h.isPositiveFrame_toSlab_iff (isOpen_Iio.union isOpen_Ioo) two_pos
    (show p.2 ∈ _ from hp.2.lt_or_eq.imp id fun e => ⟨by linarith, by linarith⟩)
    ⟨hp.1, by linarith [hp.2]⟩ ⟨by linarith [hp.1], by linarith [hp.2]⟩ u v

/-- The frames of a stack in its upper half. -/
theorem isPositiveFrame_stack_right (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂)
    {p : SpaceTime} (hp : p.2 ∈ Icc (1 / 2 : ℝ) 1) (u v : SpaceTime) :
    (S.stack S').toSlab.IsPositiveFrame p u v ↔
      S'.toSlab.IsPositiveFrame (p.1, 2 * p.2 - 1) (u.1, 2 * u.2) (v.1, 2 * v.2) := by
  obtain ⟨ε, hε, hb⟩ := S'.exists_isCollarOn_bottom
  obtain ⟨η, hη, hmid⟩ := exists_isCollarOn_stack_middle S S'
  have h := ((stack_isPieceOn_right S S').mono Ioi_subset_Ici_self).union_collar two_ne_zero
    (J := Ioo (1 / 2 - min η (ε / 2)) (1 / 2 + min η (ε / 2)))
    (fun t ht => hmid t ⟨by linarith [ht.1, min_le_left η (ε / 2)],
      by linarith [ht.2, min_le_left η (ε / 2)]⟩) hb
    fun t ht => show 2 * t + -1 < ε by linarith [ht.2, min_le_right η (ε / 2)]
  have hδ : 0 < min η (ε / 2) := lt_min hη (half_pos hε)
  simpa [← sub_eq_add_neg] using h.isPositiveFrame_toSlab_iff (isOpen_Ioi.union isOpen_Ioo) two_pos
    (show p.2 ∈ _ from hp.1.lt_or_eq.imp id fun e => ⟨by linarith, by linarith⟩)
    ⟨by linarith [hp.1], hp.2⟩ ⟨by linarith [hp.1], by linarith [hp.2]⟩ u v

/-- Stacks follow cobordisms with the same frames. -/
theorem SameFrames.stack {S : LinkCobordism L₀ L₁} {T : LinkCobordism M₀ M₁}
    {S' : LinkCobordism L₁ L₂} {T' : LinkCobordism M₁ M₂} (h : SameFrames S T)
    (h' : SameFrames S' T') : SameFrames (S.stack S') (T.stack T') := by
  intro p u v
  by_cases hp : p.2 ∈ Icc (0 : ℝ) 1
  · rcases le_total p.2 (1 / 2) with h2 | h2
    · rw [isPositiveFrame_stack_left S S' ⟨hp.1, h2⟩, isPositiveFrame_stack_left T T' ⟨hp.1, h2⟩]
      exact h _ _ _
    · rw [isPositiveFrame_stack_right S S' ⟨h2, hp.2⟩,
        isPositiveFrame_stack_right T T' ⟨h2, hp.2⟩]
      exact h' _ _ _
  · exact iff_of_false (fun hu => hp hu.1.2) fun hu => hp hu.1.2

end LinkCobordism

end Knot

end
