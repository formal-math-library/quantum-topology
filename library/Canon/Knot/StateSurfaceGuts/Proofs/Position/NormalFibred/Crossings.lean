/-
A normal annulus is a product in thin slabs about the middle discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.NormalChords
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred.Transport

/-!
# The crossings of a normal annulus in thin slabs

A normal annulus meets a thin enough slab about a middle disc only beside one of its crossings,
where it is the product of the chord of the crossing.  Between two consecutive crossings it
leaves one thin slab and comes to another one through a different side.

## Main definitions

* `SkeinStructure.Guts.Crossings`: the crossings with their chords, for a width of the slabs.
* `SkeinStructure.Guts.CrossingData`: such crossings between different edges.

## Main results

* `SkeinStructure.Guts.exists_crossings`, `SkeinStructure.Guts.IsNormalAnnulus.exists_crossingData`.
* `SkeinStructure.Guts.Crossings.exists_first`, `SkeinStructure.Guts.Crossings.exists_between`,
  `SkeinStructure.Guts.Crossings.side_ne`.
-/

open Set Topology Metric Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ}

/-- The crossings of an annulus with the middle discs: parameters, discs, chords and signs, such
that in the slabs of half width `η` the annulus is the product of its chords, and its word has no
cancellation. -/
structure Crossings (D : DiscSystem P m) (a : C(Circle × I, X)) (η : ℝ) where
  /-- The parameters of the crossings. -/
  times : Set Circle
  /-- The disc of a crossing. -/
  disc : times → Fin m
  /-- The chord of a crossing. -/
  chord : times → C(I, closedBall (0 : ℂ) 1)
  /-- The direction of a crossing. -/
  sign : times → ℝ
  finite : times.Finite
  width_pos : 0 < η
  sign_eq : ∀ w, sign w = 1 ∨ sign w = -1
  mem_middle_iff : ∀ p, a p ∈ D.middle ↔ p.1 ∈ times
  eq_slab : ∀ (w : times) (t : ℝ), |t| ≤ η → ∀ s,
    a (w * Circle.exp t, s) = D.slab (disc w) (chord w s, sign w * t)
  eq_of_slab : ∀ i z (t : ℝ), |t| ≤ η → ∀ p, a p = D.slab i (z, t) →
    ∃ w, disc w = i ∧ chord w p.2 = z ∧ p.1 = w * Circle.exp (sign w * t)
  word_length : ∀ z ∉ times, ∀ (x : X) (δ : Path x x),
    (∀ t : I, δ t = a (z * Circle.exp (2 * π * (t : ℝ)), 0)) →
    (D.word δ).toWord.length = times.ncard

/-- Crossings of an annulus whose chords all run between different edges. -/
structure CrossingData (D : DiscSystem P m) (a : C(Circle × I, X)) (η : ℝ)
    extends Crossings D a η where
  notMem_component : ∀ w, chord w 1 ∉ connectedComponentIn (D.edges (disc w)) (chord w 0)

/-- A thinner slab will do. -/
def Crossings.shrink {D : DiscSystem P m} {a : C(Circle × I, X)} {η η' : ℝ}
    (K : Crossings D a η) (h0 : 0 < η') (hle : η' ≤ η) : Crossings D a η' :=
  { K with
    width_pos := h0
    eq_slab := fun w t ht => K.eq_slab w t (ht.trans hle)
    eq_of_slab := fun i z t ht => K.eq_of_slab i z t (ht.trans hle) }

/-- A thinner slab keeps the chords between different edges. -/
def CrossingData.shrink {D : DiscSystem P m} {a : C(Circle × I, X)} {η η' : ℝ}
    (K : CrossingData D a η) (h0 : 0 < η') (hle : η' ≤ η) : CrossingData D a η' :=
  { K.toCrossings.shrink h0 hle with notMem_component := K.notMem_component }

variable {D : DiscSystem P m} {a : C(Circle × I, X)} {η : ℝ}

/-- **An annulus that crosses straight and with no cancellation has crossings in thin enough
slabs.** -/
theorem exists_crossings {T : Set Circle} (hT : T.Finite)
    (hmid : ∀ p, a p ∈ D.middle ↔ p.1 ∈ T) (R : Fin m → C(I, closedBall (0 : ℂ) 1) → Prop)
    (hcross : ∀ z ∈ T, ∃ (i : Fin m) (q : C(I, closedBall (0 : ℂ) 1)) (sgn ε : ℝ),
      (sgn = 1 ∨ sgn = -1) ∧ 0 < ε ∧ R i q ∧
        ∀ t : ℝ, |t| ≤ ε → ∀ s, a (z * Circle.exp t, s) = D.slab i (q s, sgn * t))
    (hword : ∀ z ∉ T, ∀ (x : X) (δ : Path x x),
      (∀ t : I, δ t = a (z * Circle.exp (2 * π * (t : ℝ)), 0)) →
      (D.word δ).toWord.length = T.ncard) :
    ∃ η, ∃ K : Crossings D a η, ∀ w, R (K.disc w) (K.chord w) := by
  classical
  choose di q sg ε hsg hε hR hstr using hcross
  -- the annulus off small arcs about the crossings keeps a distance from the middles
  let U : Set Circle := ⋃ w, ⋃ hw : w ∈ T, (fun t => w * Circle.exp t) '' Ioo (-ε w hw) (ε w hw)
  have hUo : IsOpen U := isOpen_iUnion fun w => isOpen_iUnion fun hw => by
    rw [show (fun t => w * Circle.exp t) = (fun v => w * v) ∘ Circle.exp from rfl, image_comp]
    exact isOpenMap_mul_left w _
      (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo)
  let F : Set X := a '' ((Uᶜ : Set Circle) ×ˢ univ)
  have hF : IsCompact F :=
    (hUo.isClosed_compl.isCompact.prod isCompact_univ).image a.continuous
  have hFm : ∀ x ∈ F, x ∉ D.middle := by
    rintro _ ⟨p, hp, rfl⟩ hm
    exact hp.1 (mem_iUnion₂.2 ⟨p.1, (hmid p).1 hm, 0,
      ⟨by linarith [hε _ ((hmid p).1 hm)], hε _ _⟩, by simp⟩)
  have hη : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z, D.slab i (z, t) ∉ F := fun i => by
    have hS : IsClosed (Prod.snd '' (D.slab i ⁻¹' F)) :=
      isClosedMap_snd_of_compactSpace _ (hF.isClosed.preimage (D.isOpenEmbedding_slab i).continuous)
    refine Filter.mem_of_superset (hS.isOpen_compl.mem_nhds ?_) fun t ht z hz =>
      ht ⟨(z, t), hz, rfl⟩
    rintro ⟨⟨z, t⟩, hz, rfl⟩
    exact hFm _ hz (mem_iUnion.2 ⟨i, _, rfl, rfl⟩)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ i z, D.slab i (z, t) ∉ F) ∧ ∀ w ∈ T, ∀ hw : w ∈ T, |t| ≤ ε w hw := by
    refine (eventually_all.2 hη).and ((eventually_all_finite hT).2 fun w hw => ?_)
    filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_le_const (hε w hw)]
      with t ht _ using ht
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
  have hgood : ∀ t : ℝ, |t| ≤ η₀ / 2 →
      (∀ i z, D.slab i (z, t) ∉ F) ∧ ∀ w ∈ T, ∀ hw : w ∈ T, |t| ≤ ε w hw := fun t ht =>
    hball (by rw [Real.dist_eq, sub_zero]; linarith)
  refine ⟨η₀ / 2, {
    times := T
    disc := fun w => di w.1 w.2
    chord := fun w => q w.1 w.2
    sign := fun w => sg w.1 w.2
    finite := hT
    width_pos := half_pos hη₀
    sign_eq := fun w => hsg w.1 w.2
    mem_middle_iff := hmid
    eq_slab := fun w t ht s => hstr w.1 w.2 t ((hgood t ht).2 w.1 w.2 w.2) s
    eq_of_slab := ?_
    word_length := hword }, fun w => hR w.1 w.2⟩
  intro i z t ht p hp
  by_cases hU : p.1 ∈ U
  · obtain ⟨w, hw, u, hu, e⟩ := mem_iUnion₂.1 hU
    have e' : w * Circle.exp u = p.1 := e
    have h1 : a (w * Circle.exp u, p.2) = _ := hstr w hw u (abs_le.2 ⟨hu.1.le, hu.2.le⟩) p.2
    rw [e', Prod.mk.eta, hp] at h1
    have hi : di w hw = i := by
      by_contra hne'
      exact disjoint_left.1 (D.disjoint_range hne') ⟨_, rfl⟩ ⟨_, h1⟩
    subst hi
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 ((D.isOpenEmbedding_slab _).injective h1)
    refine ⟨⟨w, hw⟩, rfl, h2.symm, ?_⟩
    show p.1 = w * Circle.exp (sg w hw * t)
    rw [show t = sg w hw * u from h3, ← mul_assoc]
    rcases hsg w hw with e'' | e'' <;> simp [e'', e']
  · exact absurd ⟨p, ⟨hU, mem_univ _⟩, hp⟩ ((hgood t ht).1 i z)

/-- **A normal annulus has crossing data in thin enough slabs.** -/
theorem IsNormalAnnulus.exists_crossingData (h : IsNormalAnnulus D a) :
    ∃ η, Nonempty (CrossingData D a η) := by
  obtain ⟨T, hT, ⟨hmid, hcross⟩, hword⟩ := h
  obtain ⟨η, K, hK⟩ := exists_crossings hT hmid
    (fun i q => q 1 ∉ connectedComponentIn (D.edges i) (q 0)) hcross hword
  exact ⟨η, ⟨{ K with notMem_component := hK }⟩⟩

namespace Crossings

variable (K : Crossings D a η)

/-- A crossing lies in its middle disc. -/
theorem slab_chord (w : K.times) (s : I) :
    D.slab (K.disc w) (K.chord w s, 0) = a (w, s) := by
  have := K.eq_slab w 0 (by simpa using K.width_pos.le) s
  simpa using this.symm

/-- The signs are not zero. -/
theorem sign_ne_zero (w : K.times) : K.sign w ≠ 0 := by
  rcases K.sign_eq w with h | h <;> simp [h]

/-- Beside a crossing there is no other one. -/
theorem notMem_times (w : K.times) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| ≤ η) :
    (w : Circle) * Circle.exp t ∉ K.times :=
  DiscSystem.notMem_of_near K.mem_middle_iff (K.sign_ne_zero w)
    (fun u hu => K.eq_slab w u hu 0) ht0 ht

variable (ha : IsEmbedding a)
include ha

/-- The chord of a crossing is an arc. -/
theorem isEmbedding_chord (w : K.times) : IsEmbedding (K.chord w) :=
  ((K.chord w).continuous.isClosedEmbedding fun s s' h => by
    have := K.slab_chord w s
    rw [h, K.slab_chord] at this
    exact (congrArg Prod.snd (ha.injective this)).symm).isEmbedding

/-- The thin slabs of two consecutive crossings do not meet. -/
theorem two_mul_width_lt (w : K.times) {θ : ℝ} (hw' : (w : Circle) * Circle.exp θ ∈ K.times)
    (hθ : 0 < θ) : 2 * η < θ := by
  by_contra! hle
  set w' : K.times := ⟨_, hw'⟩
  have h1 := K.eq_slab w (θ / 2) (by rw [abs_of_pos (half_pos hθ)]; linarith) 0
  have h2 := K.eq_slab w' (-(θ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hθ)]; linarith) 0
  rw [show (w' : Circle) * Circle.exp (-(θ / 2)) = w * Circle.exp (θ / 2) by
    simp only [w', mul_assoc, ← Circle.exp_add]; ring_nf, h1] at h2
  have hi : K.disc w = K.disc w' := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint_range hne) ⟨_, rfl⟩ ⟨_, h2.symm⟩
  rw [← hi] at h2
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 ((D.isOpenEmbedding_slab _).injective h2)
  have hww : w = w' := by
    refine Subtype.ext (congrArg Prod.fst (ha.injective
      (show a ((w : Circle), 0) = a ((w' : Circle), 0) from ?_)))
    rw [← K.slab_chord w 0, ← K.slab_chord w' 0, ← hi]
    exact congrArg (fun z => D.slab (K.disc w) (z, 0)) h3
  rw [← hww] at h4
  rcases K.sign_eq w with e | e <;> simp [e] at h4 <;> linarith

omit ha in
/-- From any point there is a first crossing in either direction, after one turn at most. -/
theorem exists_first (hne : K.times.Nonempty) (y : Circle) {o : ℝ} (ho : o = 1 ∨ o = -1) :
    ∃ θ ∈ Ioc 0 (2 * π), y * Circle.exp (o * θ) ∈ K.times ∧
      ∀ v ∈ Ioo 0 θ, y * Circle.exp (o * v) ∉ K.times := by
  obtain ⟨w₀, hw₀⟩ := hne
  let A : Set ℝ := {v ∈ Ioc (0 : ℝ) (2 * π) | y * Circle.exp (o * v) ∈ K.times}
  have hA : A.Finite := by
    refine K.finite.of_injOn (f := fun v => y * Circle.exp (o * v)) (fun v hv => hv.2) ?_
    intro v hv v' hv' h
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (mul_left_cancel h)
    have : l = 0 := by
      have a' : (l : ℝ) < 1 := by
        rcases ho with rfl | rfl <;>
          nlinarith [hv.1.1, hv.1.2, hv'.1.1, hv'.1.2, Real.two_pi_pos]
      have b' : (-1 : ℝ) < l := by
        rcases ho with rfl | rfl <;>
          nlinarith [hv.1.1, hv.1.2, hv'.1.1, hv'.1.2, Real.two_pi_pos]
      norm_cast at a' b'
      omega
    rcases ho with rfl | rfl <;> simpa [this] using hl
  obtain ⟨t, ht⟩ := Circle.exp_surjective (y⁻¹ * w₀)
  have hA0 : A.Nonempty := by
    refine ⟨toIocMod Real.two_pi_pos 0 (o * t),
      by simpa using toIocMod_mem_Ioc Real.two_pi_pos 0 (o * t), ?_⟩
    suffices Circle.exp (o * toIocMod Real.two_pi_pos 0 (o * t)) = Circle.exp t by
      simpa [this, ht] using hw₀
    refine Circle.exp_eq_exp.2 ?_
    rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
    rcases ho with rfl | rfl
    · exact ⟨-toIocDiv Real.two_pi_pos 0 (1 * t), by push_cast; ring⟩
    · exact ⟨toIocDiv Real.two_pi_pos 0 (-1 * t), by ring⟩
  obtain ⟨θ, hθ, hmin⟩ := Set.exists_min_image A id hA hA0
  exact ⟨θ, hθ.1, hθ.2, fun v hv hv' =>
    (hmin v ⟨⟨hv.1, hv.2.le.trans hθ.1.2⟩, hv'⟩).not_gt hv.2⟩

omit ha in
/-- A point off the open thin slabs of a crossed annulus lies between two consecutive crossings,
at least the width from both. -/
theorem exists_between (hne : K.times.Nonempty) {z : Circle}
    (hz : ∀ (w : K.times) (t : ℝ), |t| < η → z ≠ w * Circle.exp t) :
    ∃ (w : K.times) (θ u : ℝ), 0 < θ ∧ θ ≤ 2 * π ∧ (w : Circle) * Circle.exp θ ∈ K.times ∧
      (∀ v ∈ Ioo 0 θ, (w : Circle) * Circle.exp v ∉ K.times) ∧
      η ≤ u ∧ u ≤ θ - η ∧ z = w * Circle.exp u := by
  obtain ⟨u, hu, hwu, hbefore⟩ := K.exists_first hne z (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  simp only [neg_one_mul] at hwu hbefore
  obtain ⟨θ, hθ, hwθ, hafter⟩ := K.exists_first hne (z * Circle.exp (-u)) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  simp only [one_mul] at hwθ hafter
  have hz' : z = z * Circle.exp (-u) * Circle.exp u := by
    rw [mul_assoc, ← Circle.exp_add]; simp
  have huη : η ≤ u := by
    by_contra! h
    exact hz ⟨_, hwu⟩ u (by rwa [abs_of_pos hu.1]) hz'
  refine ⟨⟨_, hwu⟩, θ, u, hθ.1, hθ.2, hwθ, hafter, huη, ?_, hz'⟩
  -- the next crossing comes after the point
  rcases le_or_gt θ u with hle | hlt
  · refine absurd ?_ (hbefore (u - θ) ⟨?_, by linarith [hθ.1]⟩)
    · rwa [mul_assoc, ← Circle.exp_add, show -u + θ = -(u - θ) by ring] at hwθ
    · refine lt_of_le_of_ne (sub_nonneg.2 hle) fun e => ?_
      refine hz ⟨_, hwθ⟩ 0 (by simpa using K.width_pos) ?_
      show z = z * Circle.exp (-u) * Circle.exp θ * Circle.exp 0
      rw [show θ = u by linarith]
      simp
  · by_contra! h
    refine hz ⟨_, hwθ⟩ (u - θ) (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith) ?_
    show z = z * Circle.exp (-u) * Circle.exp θ * Circle.exp (u - θ)
    simp only [mul_assoc, ← Circle.exp_add]
    simp

omit ha in
/-- **Consecutive crossings are through two different sides.** -/
theorem side_ne (w : K.times) {θ : ℝ} (hw' : (w : Circle) * Circle.exp θ ∈ K.times) (hθ : 0 < θ)
    (hθ2 : θ ≤ 2 * π) (hnone : ∀ v ∈ Ioo 0 θ, (w : Circle) * Circle.exp v ∉ K.times) :
    (K.disc w, decide (K.sign w = 1)) ≠ (K.disc ⟨_, hw'⟩, !decide (K.sign ⟨_, hw'⟩ = 1)) :=
  DiscSystem.side_ne_of_word K.finite K.mem_middle_iff K.word_length
    (di := fun v hv => K.disc ⟨v, hv⟩) (x := fun v hv => K.chord ⟨v, hv⟩ 0)
    (sg := fun v hv => K.sign ⟨v, hv⟩) (ε := fun _ _ => η)
    (fun v hv => K.sign_eq ⟨v, hv⟩) (fun _ _ => K.width_pos)
    (fun v hv t ht => K.eq_slab ⟨v, hv⟩ t ht 0) w.2 hw' hθ hθ2 hnone

end Crossings

end SkeinStructure.Guts

end
