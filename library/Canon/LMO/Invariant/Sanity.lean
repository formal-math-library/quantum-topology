import Canon.LMO.Invariant
import Canon.LMO.Iota.Sanity
import Canon.Kontsevich.Framed.Sanity
import Canon.Kontsevich.FramedLink.Sanity
import Canon.Kontsevich.Normalized.Sanity
import Canon.Kontsevich.Nu
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.LMO.MirrorSeries
import Canon.Lemmas.LMO.PairClosure
import Canon.Lemmas.LMO.TruncatedUnit
import Canon.Lemmas.LMO.UnknotUnit
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.MorsePosition
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Lemmas.FurtherNotions.GraphCoproduct.Omega

/-!
# Tests for the modified Kontsevich integral and the elements `Ω_n`

* The modified integral `Ž`: for a framed knot it is `Ẑ · ν`; for the unknot with framing zero,
  where `Ẑ = ν`, it is `ν²`, the inverse of the square of the framed integral of the hump, and it
  is not `Ẑ`; for the unknot with framing `ε` it is `ν² · exp (ε Θ / 2)`, and for every framed
  link raising the framing of a component by one multiplies it by `exp (Θ / 2)` along the circle
  of that component, in all degrees; it begins with the diagram without chords, its term of
  degree one is half the framing times the diagram with one chord, so that it determines the
  framing; for the link without components it is the empty diagram; for the Hopf link of two
  vertical circles its term of degree one is minus the chord joining the two circles plus half
  the framings times the chords on each circle.
* `Ž` does not depend on the position of the link: isotopic framed links with the same framings
  have the same `Ž`, and on every Morse link isotopic to a framed link the formula of the source
  gives its `Ž`. The circle of the horizontal plane, which is no Morse knot, has `ν²` as the hump
  has, while the formula read on this circle itself would give `ν`.
* The series `Ž` of every framed link is group-like (Theorem 1.2 of the source), and the mirror image
  with the opposite framings has `Ž` with the terms of odd degree negated. The element `ν` is the
  notion `Kontsevich.nu`, whose terms are diagrams with dashed graphs on a circle.
* The element `Ω_n` does not depend on the position of the link either. For the link without
  components, which presents the 3-sphere, it is the unit; for a knot the correction is the
  inverse of the class of the unknot with framing `1` when the framing is positive, of the unknot
  with framing `-1` when it is negative, and there is none when the framing is zero.
* The elements `Ω_n(L)` of every framed link are group-like (Proposition 4.1 of the source).
* For `n = 1` the class `[ι_1(Ž(K))]` of a knot with framing `w` is `-w` times the empty graph
  plus graphs with two trivalent vertices; so the classes of the unknots with framings `1` and
  `-1` are invertible, they begin with `-1` and `1`, and `Ω_1` of each of these two unknots,
  which present the 3-sphere, is the unit, as for the link without components.
* Lemma 4.7 of the source for knots: `Ω_1` of a knot with framing `w` is `|w|` times the empty
  graph plus graphs with two trivalent vertices; `|w|` is the order of the first homology group
  of the manifold obtained by surgery when `w ≠ 0`. So `Ω_1` is not constant: it tells apart
  knots with framings of different absolute values.
* The cut-off in the class `[ι_n(z)]` is harmless: the terms of `z` with more than `n(k + 1)`
  chords on `k` circles go to graphs with more than `2n` trivalent vertices, for all `n` and `k`.
* The values of the source: the term of degree two of `Ž` of the unknot with framing `±1` is
  `5/24 Θ² - 1/12 X`, and the classes of the two unknots are `[ι_1(Ž(U_±))] = ∓1 + θ/16`.
* Lens spaces: `Ω_1` of the unknot with framing `f > 0` is `f - (f - 1)(f - 2)/48 θ`, where `θ`
  is the theta graph, and with framing `f < 0` it is `|f| + (|f| - 1)(|f| - 2)/48 θ`; for the
  framing `2`, which presents the real projective space, it is twice the unit, and for the
  framing `3` it is `3 - θ/24`.
* For every `n` the map `ι_n` sends each diagram with `n` chords on one circle to `(-2)^n n!` times
  the empty graph, and the class of the unknot with framing `ε` is `(-ε)^n` times the empty graph
  plus graphs with trivalent vertices. These graphs are nilpotent in `A(∅)/D_{>n}`, so the classes
  `[ι_n(Ž(U_±))]` are invertible (Lemma 3.6 of the source), and `Ω_n` of each of the two unknots,
  which present the 3-sphere, is the unit. For `n = 2`, where a circle without vertices is `-4`, the
  graphs in the two classes have two and four trivalent vertices.
* For `n = 0`, which the source excludes: the modified integral of every framed link begins with
  the diagram without chords, which `ι_0` sends to the empty graph, and modulo the graphs with
  trivalent vertices no other term counts; so `Ω_0` of every framed link is the unit.
* Links with two components. The element `ν` is joined along every component: in degree two
  `Ž` is `Ẑ` plus `1/24` times the difference of the two diagrams with two chords on the first
  circle, and the same on the second circle. The correction in `Ω_n` counts the eigenvalues of
  the linking matrix, not the signs of the framings: for two components with framings zero and
  linking number not zero, such as the Hopf link, the matrix has one positive and one negative
  eigenvalue, and `Ω_n` carries the inverse classes of both unknots.
-/

noncomputable section

namespace LMO

namespace InvariantSanity

open scoped Manifold

open ChordDiagram Kontsevich

/-- The element `ν` is the inverse of the framed integral of the hump. -/
theorem nu_mul : modifiedIntegral.nu * framedIntegral hump 0 = 1 :=
  Ring.inverse_mul_cancel _ FramedSanity.isUnit_framedIntegral_hump

/-- Value. For the unknot with framing zero, drawn as the hump, `Ẑ` is `ν`. -/
theorem nu_eq : modifiedIntegral.nu = finalFramedIntegral hump 0 :=
  FramedSanity.finalFramedIntegral_hump.symm

/-- Property. For a framed knot `Ž(K) = Ẑ(K) · ν` in the completed algebra of chord diagrams. -/
theorem modifiedIntegral_knot (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    modifiedIntegral L = framedLinkIntegral L * modifiedIntegral.nu := by
  rw [mul_comm]
  rfl

/-- The integral `Ẑ` of the unknot with framing `ε`, read on the hump, which is a Morse knot. -/
theorem framedLinkIntegral_unknot (ε : ℤ) :
    framedLinkIntegral (omega.unknot ε) = finalFramedIntegral hump (fun _ => ε) :=
  FramedLinkSanity.framedLinkIntegral_of_isMorse (omega.unknot ε) IntegralSanity.isMorse_hump

/-- Value. For the unknot with framing zero `Ž` is `ν²`. -/
theorem modifiedIntegral_unknot_zero :
    modifiedIntegral (omega.unknot 0) = modifiedIntegral.nu * modifiedIntegral.nu := by
  rw [modifiedIntegral_knot, framedLinkIntegral_unknot, nu_eq]
  rfl

/-- Value. For the unknot with framing zero `Ž` is the inverse of the square of the framed
integral of the hump. -/
theorem modifiedIntegral_unknot_zero_mul :
    modifiedIntegral (omega.unknot 0) * framedIntegral hump 0 ^ 2 = 1 := by
  rw [modifiedIntegral_unknot_zero, pow_two, mul_mul_mul_comm, nu_mul, one_mul]

/-- Value. For the unknot with framing `ε`, drawn as the hump, `Ž` is `ν² · exp (ε Θ / 2)`, in
all degrees. -/
theorem modifiedIntegral_unknot (ε : ℤ) :
    modifiedIntegral (omega.unknot ε)
      = modifiedIntegral.nu * modifiedIntegral.nu * framedIntegral.expTheta ((ε : ℂ) / 2) := by
  have h2 : numCritical hump 0 / 2 = 2 := by
    rw [numCritical_of_height_eq_humpHeight hump rfl]
  have hz : framedIntegral.toFramed (integral hump) = framedIntegral hump 0 :=
    (FramedSanity.framedIntegral_zero hump).symm
  rw [modifiedIntegral_knot, framedLinkIntegral_unknot, FramedSanity.finalFramedIntegral_knot,
    FramedSanity.framedIntegral_knot, h2, hz]
  change framedIntegral hump 0 * framedIntegral.expTheta ((ε : ℂ) / 2) * modifiedIntegral.nu ^ 2
      * modifiedIntegral.nu = _
  linear_combination
    (framedIntegral.expTheta ((ε : ℂ) / 2) * modifiedIntegral.nu ^ 2) * nu_mul

/-- Property. The framing formula for `Ž`, in all degrees and for every framed link: raising the
framing number of the `i`-th component by one multiplies `Ž` by `exp (Θ / 2)` along the `i`-th
circle. -/
theorem modifiedIntegral_update {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (i : Fin k) :
    modifiedIntegral ⟨L.toLink, Function.update L.framing i (L.framing i + 1)⟩
      = Space.Completed.connectedSum i (framedIntegral.expTheta (1 / 2)) (modifiedIntegral L) := by
  unfold modifiedIntegral
  rw [FramedLinkSanity.framedLinkIntegral_update, Space.Completed.foldr_connectedSum_comm]

/-- Property (invariance). `Ž` is an invariant of framed oriented links, in whatever position: two
framed links whose underlying links are isotopic, component by component, and whose framing numbers
agree have the same `Ž`. -/
theorem modifiedIntegral_eq_of_isotopic {k : ℕ}
    {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (h : L.toLink.IsotopicB L'.toLink) (hw : L.framing = L'.framing) :
    modifiedIntegral L = modifiedIntegral L' := by
  unfold modifiedIntegral
  rw [FramedLinkSanity.framedLinkIntegral_eq_of_isotopic L L' h hw]

/-- Property (the formula of the source). Let `D` be a Morse link isotopic to the link underlying
`L`, with `s_i` maxima of the height on its `i`-th component, and let `Z(D)` be its framed integral
with the framing numbers of `L`. Then `Ž(L) = Z(D) # (ν ^ (s_1 + 1) ⊗ ⋯ ⊗ ν ^ (s_k + 1))`, whatever
`D` is. -/
theorem modifiedIntegral_eq_foldr_framedIntegral {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    {D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : L.toLink.IsotopicB D)
    (hD : D.IsMorse) :
    modifiedIntegral L = (List.finRange k).foldr
      (fun i x => Space.Completed.connectedSum i
        (Ring.inverse (framedIntegral hump 0) ^ (finalIntegral.numMaxima D i + 1)) x)
      (framedIntegral D L.framing) := by
  unfold modifiedIntegral
  rw [FramedLinkSanity.framedLinkIntegral_eq_finalFramedIntegral L h hD]
  simp only [pow_succ']
  exact (Space.Completed.foldr_connectedSum_mul _ _ _ _).symm

/-- Property. Every framed link, in whatever position, has one `Ž`: some Morse link is isotopic to
the link underlying it, and the formula of the source gives one series on all these Morse links. -/
theorem existsUnique_modifiedIntegral {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃! z : Space.Completed ℂ k, ∃ D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k,
      L.toLink.IsotopicB D ∧ D.IsMorse ∧
        (List.finRange k).foldr
          (fun i x => Space.Completed.connectedSum i
            (Ring.inverse (framedIntegral hump 0) ^ (finalIntegral.numMaxima D i + 1)) x)
          (framedIntegral D L.framing) = z := by
  obtain ⟨D, hD, hm⟩ := L.toLink.exists_isotopic_isMorse
  refine ⟨modifiedIntegral L,
    ⟨D, hD, hm, (modifiedIntegral_eq_foldr_framedIntegral L hD hm).symm⟩, ?_⟩
  rintro _ ⟨D', hD', hm', rfl⟩
  exact (modifiedIntegral_eq_foldr_framedIntegral L hD' hm').symm

/-- The element `ν` begins with the diagram without chords. -/
theorem nu_apply_zero : (modifiedIntegral.nu 0 : Space ℂ 1) = 1 :=
  Space.Completed.ringInverse_apply_zero (FramedSanity.framedIntegral_knot_apply_zero hump 0)

/-- The element `ν` has no term of degree one. -/
theorem nu_apply_one : (modifiedIntegral.nu 1 : Space ℂ 1) = 0 := by
  unfold modifiedIntegral.nu
  rw [Space.Completed.ringInverse_apply_one (FramedSanity.framedIntegral_knot_apply_zero hump 0),
    FramedSanity.framedIntegral_knot_apply_one]
  simp

/-- Value. The modified integral of a framed knot begins with the diagram without chords. -/
theorem modifiedIntegral_knot_apply_zero
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (modifiedIntegral L 0 : Space ℂ 1) = 1 := by
  rw [modifiedIntegral_knot, Space.Completed.mul_apply_zero,
    FramedLinkSanity.framedLinkIntegral_apply_zero, nu_apply_zero, one_mul]

/-- Value. The term of degree one of the modified integral of a knot with framing `w` is `w / 2`
times the diagram `Θ` with one chord. -/
theorem modifiedIntegral_knot_apply_one
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (modifiedIntegral L 1 : Space ℂ 1)
      = ((L.framing 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) := by
  rw [modifiedIntegral_knot, Space.Completed.mul_apply_one,
    FramedLinkSanity.framedLinkIntegral_apply_zero, FramedLinkSanity.framedLinkIntegral_apply_one,
    nu_apply_zero, nu_apply_one, mul_zero, zero_add, mul_one]

/-- Joining to a circle a series that begins with the diagram without chords and has no term of
degree one changes neither the term of degree zero nor the term of degree one. -/
theorem connectedSum_apply_zero_one {k : ℕ} (i : Fin k) {a : Space.Completed ℂ 1}
    (h0 : (a 0 : Space ℂ 1) = 1) (h1 : (a 1 : Space ℂ 1) = 0) (x : Space.Completed ℂ k) :
    (Space.Completed.connectedSum i a x 0 : Space ℂ k) = x 0 ∧
      (Space.Completed.connectedSum i a x 1 : Space ℂ k) = x 1 := by
  constructor
  · rw [Space.Completed.connectedSum_apply_zero, h0, Space.one_eq_of,
      Space.connectedSum_of_empty]
  · rw [Space.Completed.connectedSum_apply_one, h0, h1, Space.one_eq_of,
      Space.connectedSum_of_empty, map_zero, LinearMap.zero_apply, add_zero]

/-- Value (a link with two components). For the Hopf link of two vertical circles with framings
`w 0` and `w 1` the term of degree one of `Ž` is that of the framed integral: minus the chord
joining the two circles, plus `w i / 2` times the chord with both feet on the `i`-th circle.
The elements `ν` joined to each of the two components, in `Ẑ` and in `Ž`, begin with the
diagram without chords and have no term of degree one. -/
theorem modifiedIntegral_roundHopf_apply_one (w : Fin 2 → ℤ) :
    (modifiedIntegral (⟨FramedSanity.roundHopf, w⟩ :
        Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) 1 : Space ℂ 2)
      = -Space.of ℂ (OnCircles.mk ![[0], [0]] (by decide))
        + ((w 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0], []] (by decide))
        + ((w 1 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[], [0, 0]] (by decide)) := by
  have hl : List.finRange 2 = [0, 1] := rfl
  unfold modifiedIntegral
  rw [hl, List.foldr_cons, List.foldr_cons, List.foldr_nil,
    (connectedSum_apply_zero_one 0 nu_apply_zero nu_apply_one _).2,
    (connectedSum_apply_zero_one 1 nu_apply_zero nu_apply_one _).2]
  exact FramedLinkSanity.framedLinkIntegral_roundHopf_apply_one w

/-- Property. The modified integral tells the framings of the unknot apart. -/
theorem modifiedIntegral_unknot_injective {ε ε' : ℤ}
    (h : modifiedIntegral (omega.unknot ε) = modifiedIntegral (omega.unknot ε')) : ε = ε' := by
  have h1 := congrArg (fun x : Space.Completed ℂ 1 => Space.orderCount ℂ 1 1 (x 1 : Space ℂ 1)) h
  simp only [modifiedIntegral_knot_apply_one, map_smul, Space.orderCount_of,
    OnCircles.order_theta, if_pos, smul_eq_mul, mul_one] at h1
  have h2 : (ε : ℂ) = (ε' : ℂ) := by
    have h3 : (((omega.unknot ε).framing 0 : ℤ) : ℂ) = (ε : ℂ) := rfl
    have h4 : (((omega.unknot ε').framing 0 : ℤ) : ℂ) = (ε' : ℂ) := rfl
    rw [h3, h4] at h1
    linear_combination 2 * h1
  exact_mod_cast h2

/-- The element `ν` is not the unit: the integral of the hump has a term of degree two. -/
theorem nu_ne_one : modifiedIntegral.nu ≠ 1 := by
  intro h
  have hF : framedIntegral hump 0 = 1 := by
    have := nu_mul
    rwa [h, one_mul] at this
  have h2 := FramedSanity.framedIntegral_knot_apply_two hump 0
  rw [hF, Space.Completed.one_apply, if_neg (by norm_num)] at h2
  have h3 : unframedSection ℂ 1 (integral hump 2 : ReducedSpace ℂ 1) = 0 := by
    rw [h2]
    simp
  have h4 := unframedSection_injective ℂ (h3.trans (map_zero _).symm)
  have h5 : (integral hump 2 : ReducedSpace ℂ 1)
      = (1 / 24 : ℂ) • ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) :=
    IntegralSanity.integral_hump_apply_two
  rw [h5] at h4
  exact ReducedSpace.of_cross_ne_zero ℂ (by decide)
    ((smul_eq_zero.1 h4).resolve_left (by norm_num))

/-- The square of `ν` is not `ν`. -/
theorem nu_mul_nu_ne : modifiedIntegral.nu * modifiedIntegral.nu ≠ modifiedIntegral.nu := by
  intro h
  have h1 := congrArg (fun x => x * framedIntegral hump 0) h
  simp only [mul_assoc, nu_mul, mul_one] at h1
  exact nu_ne_one h1

/-- Value, outside Morse position. The circle of the horizontal plane is an unknot, but not a Morse
knot: every point of it is critical for the height. With framing zero it has `Ž = ν²`, the value
of the hump. The formula read on the circle itself, which has no maximum, would give `ν`. -/
theorem modifiedIntegral_planeUnknot :
    Knot.unknot.IsotopicB hump ∧ ¬ Knot.unknot.IsMorse ∧
      modifiedIntegral
          (⟨Knot.unknot, 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) =
        modifiedIntegral.nu * modifiedIntegral.nu ∧
      finalFramedIntegral Knot.unknot 0 * modifiedIntegral.nu = modifiedIntegral.nu ∧
      modifiedIntegral.nu * modifiedIntegral.nu ≠ modifiedIntegral.nu := by
  refine ⟨IntegralSanity.unknot_isotopic_hump, IntegralSanity.numCritical_unknot.2, ?_, ?_,
    nu_mul_nu_ne⟩
  · rw [← modifiedIntegral_unknot_zero]
    exact modifiedIntegral_eq_of_isotopic IntegralSanity.unknot_isotopic_hump rfl
  · rw [(FramedSanity.finalFramedIntegral_unknot 0).2, FramedSanity.framedIntegral_zero,
      NormalizedSanity.ofMorse_unknot.1, FramedSanity.toFramed_one, one_mul]

/-- Non-example. `Ž` is not `Ẑ`: for the unknot with framing zero `Ž` is `ν²` and `Ẑ` is `ν`. -/
theorem modifiedIntegral_unknot_zero_ne :
    modifiedIntegral (omega.unknot 0) ≠ framedLinkIntegral (omega.unknot 0) := by
  rw [modifiedIntegral_unknot_zero, framedLinkIntegral_unknot]
  exact fun h => nu_mul_nu_ne (h.trans nu_eq.symm)

/-- A chord diagram without circles has no chords. -/
theorem order_zero_circles (D : OnCircles 0) : D.order = 0 := by
  unfold OnCircles.order
  simp

/-- Without circles the space of chord diagrams has no part of positive degree. -/
theorem eq_zero_of_mem_degree_zero_circles {d : ℕ} (hd : d ≠ 0) {x : Space ℂ 0}
    (hx : x ∈ Space.degree ℂ 0 d) : x = 0 := by
  have hbot : Space.degree ℂ 0 d = ⊥ := by
    unfold Space.degree
    rw [Submodule.span_eq_bot]
    rintro _ ⟨D, hD, rfl⟩
    exact absurd ((order_zero_circles D).symm.trans hD) (Ne.symm hd)
  rw [hbot] at hx
  exact (Submodule.mem_bot ℂ).1 hx

/-- Value. For the link without components `Ž` is the empty chord diagram. -/
theorem modifiedIntegral_empty (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0)
    (d : ℕ) :
    (modifiedIntegral L d : Space ℂ 0)
      = if d = 0 then Space.of ℂ (OnCircles.mk (fun _ => []) isCode_empty) else 0 := by
  split_ifs with hd
  · subst hd
    exact (FramedLinkSanity.framedLinkIntegral_empty L).1
  · exact eq_zero_of_mem_degree_zero_circles hd (modifiedIntegral L d).2

/-- Value. For the link without components, which presents the 3-sphere, `Ω_n` is the unit: the
empty graph. -/
theorem omega_empty (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    omega n L = 1 := by
  have hle := Matrix.posInertia_add_negInertia_le
    ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ))
  rw [Fintype.card_fin] at hle
  have hp : ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia = 0 :=
    by omega
  have hn : ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia = 0 :=
    by omega
  unfold omega
  rw [hp, hn, pow_zero, pow_zero, one_mul, one_mul]
  unfold omega.iotaClass
  rw [Finset.sum_eq_single 0]
  · rw [modifiedIntegral_empty, if_pos rfl, IotaSanity.iota_empty, map_one]
  · intro d _ hd
    rw [modifiedIntegral_empty, if_neg hd, map_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

/-- The linking matrix of a framed knot is its framing. -/
theorem linkingMatrix_knot (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)
      = Matrix.diagonal fun _ => (L.framing 0 : ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  simp [Knot.Link.linkingMatrix, Knot.IntFramedLink.toSphere]

/-- Property. For a knot with positive framing, `Ω_n` is the class of `ι_n(Ž)` of the knot
divided by that of the unknot with framing `1`: the linking matrix has one positive and no
negative eigenvalue. -/
theorem omega_knot_pos (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : 0 < L.framing 0) :
    omega n L = Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot 1)))
      * omega.iotaClass ℂ n (modifiedIntegral L) := by
  unfold omega
  rw [linkingMatrix_knot, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal,
    Fintype.card_subtype, Fintype.card_subtype]
  have h1 : (0 : ℝ) < (L.framing 0 : ℝ) := by exact_mod_cast h
  have h2 : ¬ ((L.framing 0 : ℝ) < 0) := not_lt.2 h1.le
  simp [h1, h2]

/-- Property. For a knot with negative framing, `Ω_n` is the class of `ι_n(Ž)` of the knot
divided by that of the unknot with framing `-1`. -/
theorem omega_knot_neg (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : L.framing 0 < 0) :
    omega n L = Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-1))))
      * omega.iotaClass ℂ n (modifiedIntegral L) := by
  unfold omega
  rw [linkingMatrix_knot, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal,
    Fintype.card_subtype, Fintype.card_subtype]
  have h1 : (L.framing 0 : ℝ) < 0 := by exact_mod_cast h
  have h2 : ¬ ((0 : ℝ) < (L.framing 0 : ℝ)) := not_lt.2 h1.le
  simp [h1, h2]

/-- Property. For a knot with framing zero there is no correction: the linking matrix has no
eigenvalue other than zero. -/
theorem omega_knot_zero (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : L.framing 0 = 0) : omega n L = omega.iotaClass ℂ n (modifiedIntegral L) := by
  unfold omega
  rw [linkingMatrix_knot, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal,
    Fintype.card_subtype, Fintype.card_subtype]
  simp [h]

/-- Value. For `n = 1` the class `[ι_1(Ž(K))]` of a knot with framing `w` is `-w` times the
empty graph plus a combination of graphs with two trivalent vertices: the diagram with one chord,
whose coefficient in `Ž(K)` is `w / 2`, goes to `-2` times the empty graph. -/
theorem iotaClass_knot (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ m ∈ Jacobi.Space.trivalentPart ℂ Empty 2,
      omega.iotaClass ℂ 1 (modifiedIntegral L)
        = Jacobi.Space.Truncated.mk ℂ 1 ((-(L.framing 0 : ℂ)) • 1 + m) := by
  obtain ⟨m, hm, h⟩ := iota_one_sum ℂ (-2 * ((1 : ℕ) : ℂ)) (modifiedIntegral L)
    ((L.framing 0 : ℂ) / 2) (modifiedIntegral_knot_apply_one L)
  refine ⟨m, hm, ?_⟩
  have h2 : -2 * ((1 : ℕ) : ℂ) * ((L.framing 0 : ℂ) / 2) = -(L.framing 0 : ℂ) := by
    push_cast
    ring
  rw [h2] at h
  exact congrArg (Jacobi.Space.Truncated.mk ℂ 1) h

/-- Property. For `n = 1` the class of the unknot with framing `1` or `-1` is invertible, so that
the powers in `Ω_1` are powers of true inverses. -/
theorem isUnit_iotaClass_unknot :
    IsUnit (omega.iotaClass ℂ 1 (modifiedIntegral (omega.unknot 1))) ∧
      IsUnit (omega.iotaClass ℂ 1 (modifiedIntegral (omega.unknot (-1)))) := by
  constructor
  · obtain ⟨m, hm, h⟩ := iotaClass_knot (omega.unknot 1)
    rw [h]
    exact Jacobi.Space.Truncated.isUnit_mk_add ℂ (by norm_num)
      (show (-(((omega.unknot 1).framing 0 : ℤ) : ℂ)) * (-(((omega.unknot 1).framing 0 : ℤ) : ℂ))
        = 1 by simp [omega.unknot]) hm
  · obtain ⟨m, hm, h⟩ := iotaClass_knot (omega.unknot (-1))
    rw [h]
    exact Jacobi.Space.Truncated.isUnit_mk_add ℂ (by norm_num)
      (show (-(((omega.unknot (-1)).framing 0 : ℤ) : ℂ)) *
        (-(((omega.unknot (-1)).framing 0 : ℤ) : ℂ)) = 1 by simp [omega.unknot]) hm

/-- Value. The unknot with framing `1` presents the 3-sphere, and `Ω_1` of it is the unit, as
for the link without components. -/
theorem omega_unknot_pos : omega 1 (omega.unknot 1) = 1 := by
  rw [omega_knot_pos 1 (omega.unknot 1) (show (0 : ℤ) < 1 by norm_num)]
  exact Ring.inverse_mul_cancel _ isUnit_iotaClass_unknot.1

/-- Value. The unknot with framing `-1` presents the 3-sphere, and `Ω_1` of it is the unit, as
for the link without components. -/
theorem omega_unknot_neg : omega 1 (omega.unknot (-1)) = 1 := by
  rw [omega_knot_neg 1 (omega.unknot (-1)) (show (-1 : ℤ) < 0 by norm_num)]
  exact Ring.inverse_mul_cancel _ isUnit_iotaClass_unknot.2

/-- Property. The cut-off in the class `[ι_n(z)]` is harmless: a term of `z` with `d` chords on
`k` circles goes to graphs with `2d - 2nk` trivalent vertices, so the terms with more than
`n(k + 1)` chords vanish modulo the graphs with more than `2n` trivalent vertices, and the class
is that of the sum of the images of the terms of degree less than `N`, for any larger `N`. -/
theorem iotaClass_eq_sum_range (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) {k : ℕ}
    (z : Space.Completed R k) {N : ℕ} (hN : n * (k + 1) + 1 ≤ N) :
    omega.iotaClass R n z
      = Jacobi.Space.Truncated.mk R n
        (∑ d ∈ Finset.range N, iota R n k (z d)) := by
  unfold omega.iotaClass
  rw [← Finset.sum_range_add_sum_Ico _ hN, map_add, left_eq_add, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd' := (Finset.mem_Ico.mp hd).1
  refine Jacobi.Space.Truncated.mk_eq_zero_of_mem R ?_ (iota_mem_trivalentPart R _ n k (z d).2)
  have h1 : n * (k + 1) = n * k + n := Nat.mul_succ n k
  have h2 : 2 * n * k = 2 * (n * k) := Nat.mul_assoc 2 n k
  omega

/-- The inverse of the class of the unknot with framing `ε = ±1`, times the class of
`-w + m`, is the class of `εw` plus graphs with two trivalent vertices. -/
theorem inverse_iotaClass_unknot_mul (ε : ℤ) (hε : ε * ε = 1) (c : ℂ)
    {m : Jacobi.Space ℂ Empty} (hm : m ∈ Jacobi.Space.trivalentPart ℂ Empty 2) :
    ∃ y ∈ Jacobi.Space.trivalentPart ℂ Empty 2,
      Ring.inverse (omega.iotaClass ℂ 1 (modifiedIntegral (omega.unknot ε)))
          * Jacobi.Space.Truncated.mk ℂ 1 ((-c) • 1 + m)
        = Jacobi.Space.Truncated.mk ℂ 1 (((ε : ℂ) * c) • 1 + y) := by
  obtain ⟨u, hu, h⟩ := iotaClass_knot (omega.unknot ε)
  have hf : (((omega.unknot ε).framing 0 : ℤ) : ℂ) = (ε : ℂ) := rfl
  rw [hf] at h
  have hε' : (-(ε : ℂ)) * (-(ε : ℂ)) = 1 := by
    rw [neg_mul_neg]
    exact_mod_cast hε
  have hunit : IsUnit (omega.iotaClass ℂ 1 (modifiedIntegral (omega.unknot ε))) := by
    rw [h]
    exact Jacobi.Space.Truncated.isUnit_mk_add ℂ (by norm_num) hε' hu
  have hy := add_mem (Submodule.smul_mem _ (-(ε : ℂ)) hm) (Submodule.smul_mem _ c hu)
  refine ⟨_, hy, (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hunit).mpr ?_⟩
  rw [h, Jacobi.Space.Truncated.mk_add_mul_mk_add ℂ (by norm_num) _ _ hu hy]
  congr 2
  · congr 1
    linear_combination c * hε'
  · rw [smul_add, smul_smul, hε', one_smul, smul_smul, add_assoc, ← add_smul]
    have h0 : -(ε : ℂ) * c + (ε : ℂ) * c = 0 := by ring
    rw [h0, zero_smul, add_zero]

/-- Value (Lemma 4.7 of the source, for knots). For a framed knot with framing `w`, the element
`Ω_1` is `|w|` times the empty graph plus a combination of graphs with two trivalent vertices:
its part of degree zero is the order `|w|` of the first homology group of the manifold obtained
by surgery on the knot when `w ≠ 0`, and zero when `w = 0`. -/
theorem omega_one_knot (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ y ∈ Jacobi.Space.trivalentPart ℂ Empty 2,
      omega 1 L = Jacobi.Space.Truncated.mk ℂ 1 (((|L.framing 0| : ℤ) : ℂ) • 1 + y) := by
  obtain ⟨m, hm, h⟩ := iotaClass_knot L
  rcases lt_trichotomy (L.framing 0) 0 with hneg | hzero | hpos
  · obtain ⟨y, hy, hy'⟩ := inverse_iotaClass_unknot_mul (-1) (by norm_num) (L.framing 0 : ℂ) hm
    refine ⟨y, hy, ?_⟩
    rw [omega_knot_neg 1 L hneg, h, hy', abs_of_neg hneg]
    push_cast
    rw [neg_one_mul]
  · refine ⟨m, hm, ?_⟩
    rw [omega_knot_zero 1 L hzero, h, hzero]
    simp
  · obtain ⟨y, hy, hy'⟩ := inverse_iotaClass_unknot_mul 1 (by norm_num) (L.framing 0 : ℂ) hm
    refine ⟨y, hy, ?_⟩
    rw [omega_knot_pos 1 L hpos, h, hy', abs_of_pos hpos]
    push_cast
    rw [one_mul]

/-- Modulo the graphs with more than two trivalent vertices, the coefficient of the empty graph
in the class of a multiple of the empty graph plus graphs with two trivalent vertices is well
defined. -/
theorem coeff_eq_of_mk_eq {a b : ℂ} {y y' : Jacobi.Space ℂ Empty}
    (hy : y ∈ Jacobi.Space.trivalentPart ℂ Empty 2)
    (hy' : y' ∈ Jacobi.Space.trivalentPart ℂ Empty 2)
    (h : Jacobi.Space.Truncated.mk ℂ 1 (a • 1 + y) = Jacobi.Space.Truncated.mk ℂ 1 (b • 1 + y')) :
    a = b := by
  have h0 : Jacobi.Space.Truncated.mk ℂ 1 ((a - b) • 1 + (y - y')) = 0 := by
    have e : (a - b) • (1 : Jacobi.Space ℂ Empty) + (y - y') = (a • 1 + y) - (b • 1 + y') := by
      rw [sub_smul]
      abel
    rw [e, map_sub, h, sub_self]
  have h1 := (Jacobi.Space.Truncated.mk_eq_zero_iff ℂ 1 _).1 h0 0 (by norm_num)
  rw [map_add, map_smul, Jacobi.Space.vertexProj_of_mem ℂ 0 (Jacobi.Space.one_mem_trivalentPart ℂ),
    Jacobi.Space.vertexProj_of_mem_ne ℂ (by norm_num) (sub_mem hy hy'), add_zero] at h1
  have h2 := congrArg (aug ℂ) h1
  rw [map_smul, aug_one, map_zero, smul_eq_mul, mul_one] at h2
  exact sub_eq_zero.1 h2

/-- Property. `Ω_1` is not constant on knots: two framed knots with the same `Ω_1` have framings
of the same absolute value, so `Ω_1` tells apart the manifolds obtained by surgery on knots with
framings of different absolute values, whose first homology groups have different orders. -/
theorem abs_framing_eq_of_omega_one_eq
    (L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h : omega 1 L = omega 1 L') :
    |L.framing 0| = |L'.framing 0| := by
  obtain ⟨y, hy, e⟩ := omega_one_knot L
  obtain ⟨y', hy', e'⟩ := omega_one_knot L'
  rw [e, e'] at h
  exact_mod_cast coeff_eq_of_mk_eq hy hy' h

/-- The diagram `Θ²` of two chords side by side is the square of the diagram `Θ`. -/
theorem theta_sq :
    Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 2
      = Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
  rw [pow_two, Space.mul_eq_connectedSum, Space.connectedSum_of_mk_eq_of]
  congr 1
  decide

/-- The term of degree two of `ν` is `1/24` times the difference of the diagram `Θ²` of two
chords side by side and the diagram `X` of two crossing chords. -/
theorem nu_apply_two :
    (modifiedIntegral.nu 2 : Space ℂ 1)
      = (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
          - Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
  rw [nu_eq, FramedSanity.finalFramedIntegral_hump_apply_two]

/-- Value. The term of degree two of the modified integral of the unknot with framing `ε`, drawn
as the hump: `(ε² / 8 + 1 / 12) Θ² - 1 / 12 X`, where `Θ²` is the diagram of two chords side by
side and `X` the diagram of two crossing chords. For `ε = ±1` this is `5/24 Θ² - 1/12 X`. -/
theorem modifiedIntegral_unknot_apply_two (ε : ℤ) :
    (modifiedIntegral (omega.unknot ε) 2 : Space ℂ 1)
      = ((ε : ℂ) ^ 2 / 8 + 1 / 12) • Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
        - (1 / 12 : ℂ) • Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  have hF0 := FramedSanity.finalFramedIntegral_knot_apply_zero hump (fun _ => ε)
  have hfr0 := FramedSanity.framedIntegral_knot_apply_zero hump (fun _ => ε)
  have hfr2 : (framedIntegral hump (fun _ => ε) 2 : Space ℂ 1)
      = (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
          - Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)))
        + ((ε : ℂ) ^ 2 / 8) • Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
    have h0 := FramedSanity.framedIntegral_knot_apply_two hump 0
    rw [FramedSanity.framedIntegral_hump_apply_two] at h0
    simp only [Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, zero_smul, add_zero] at h0
    rw [FramedSanity.framedIntegral_knot_apply_two, ← h0, theta_sq]
  have hnu2 : ((modifiedIntegral.nu ^ 2) 2 : Space ℂ 1)
      = (2 : ℂ) • (modifiedIntegral.nu 2 : Space ℂ 1) := by
    rw [pow_two, Space.Completed.mul_apply_two, nu_apply_zero, nu_apply_one, mul_zero, add_zero,
      one_mul, mul_one, two_smul]
  have hF2 : (finalFramedIntegral hump (fun _ => ε) 2 : Space ℂ 1)
      = (2 : ℂ) • (modifiedIntegral.nu 2 : Space ℂ 1)
        + (framedIntegral hump (fun _ => ε) 2 : Space ℂ 1) := by
    have hc : numCritical hump 0 / 2 = 2 := by
      rw [numCritical_of_height_eq_humpHeight hump rfl]
    have h1 : ((modifiedIntegral.nu ^ 2) 1 : Space ℂ 1) = 0 := by
      rw [Space.Completed.pow_apply_one nu_apply_zero, nu_apply_one, smul_zero]
    have h0 : ((modifiedIntegral.nu ^ 2) 0 : Space ℂ 1) = 1 :=
      Space.Completed.pow_apply_zero nu_apply_zero 2
    rw [FramedSanity.finalFramedIntegral_knot, hc]
    change ((framedIntegral hump (fun _ => ε) * modifiedIntegral.nu ^ 2) 2 : Space ℂ 1) = _
    rw [Space.Completed.mul_apply_two, hfr0, h0, h1, hnu2, one_mul, mul_zero, add_zero,
      mul_one]
  have hmod : modifiedIntegral (omega.unknot ε)
      = finalFramedIntegral hump (fun _ => ε) * modifiedIntegral.nu := by
    rw [modifiedIntegral_knot, framedLinkIntegral_unknot]
  rw [hmod, Space.Completed.mul_apply_two, hF0, hF2, hfr2, nu_apply_zero, nu_apply_one,
    nu_apply_two, mul_zero, add_zero, one_mul, mul_one]
  simp only [smul_add, smul_smul, add_smul, sub_eq_add_neg]
  module

/-- The class `[ι_1(Ž(U_ε))]` of the unknot with framing `ε = ±1`, drawn as the hump: `-ε`
times the empty graph plus `1/16` times the theta graph. -/
theorem iotaClass_unknot (ε : ℤ) (hε : (ε : ℂ) ^ 2 = 1) :
    omega.iotaClass ℂ 1 (modifiedIntegral (omega.unknot ε))
      = Jacobi.Space.Truncated.mk ℂ 1
        ((-(ε : ℂ)) • 1 + (1 / 16 : ℂ) • Jacobi.Diagram.theta.cls ℂ) := by
  change Jacobi.Space.Truncated.mk ℂ 1
    (∑ d ∈ Finset.range 3,
      iota.withLoop ℂ (-2 * ((1 : ℕ) : ℂ)) 1 1 (modifiedIntegral (omega.unknot ε) d)) = _
  congr 1
  have h1 : (modifiedIntegral (omega.unknot ε) 1 : Space ℂ 1)
      = ((ε : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) :=
    modifiedIntegral_knot_apply_one (omega.unknot ε)
  have ha : algebraMap ℚ ℂ (1 / 6) = (1 / 6 : ℂ) := by norm_num
  have hb : algebraMap ℚ ℂ (-1 / 3) = (-1 / 3 : ℂ) := by norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    iota_eq_zero_of_mem_degree_zero ℂ _ 0 (modifiedIntegral (omega.unknot ε) 0).2, h1,
    modifiedIntegral_unknot_apply_two, hε, map_smul, map_sub, map_smul, map_smul,
    iota_one_theta, iota_one_side, iota_one_cross, ha, hb, zero_add, smul_smul, smul_smul,
    smul_smul, ← sub_smul]
  congr 2 <;> norm_num

/-- Value. The class of the unknot with framing `1` is `[ι_1(Ž(U₊))] = -1 + θ/16`, where `θ` is
the theta graph: the value of the source. -/
theorem iotaClass_unknot_pos :
    omega.iotaClass ℂ 1 (modifiedIntegral (omega.unknot 1))
      = Jacobi.Space.Truncated.mk ℂ 1 (-1 + (1 / 16 : ℂ) • Jacobi.Diagram.theta.cls ℂ) := by
  rw [iotaClass_unknot 1 (by norm_num)]
  congr 2
  simp

/-- Value. The class of the unknot with framing `-1` is `[ι_1(Ž(U₋))] = 1 + θ/16`, where `θ` is
the theta graph: the value of the source. -/
theorem iotaClass_unknot_neg :
    omega.iotaClass ℂ 1 (modifiedIntegral (omega.unknot (-1)))
      = Jacobi.Space.Truncated.mk ℂ 1 (1 + (1 / 16 : ℂ) • Jacobi.Diagram.theta.cls ℂ) := by
  rw [iotaClass_unknot (-1) (by norm_num)]
  congr 2
  simp

/-- The theta graph has two trivalent vertices. -/
theorem theta_mem_trivalentPart :
    Jacobi.Diagram.theta.cls ℂ ∈ Jacobi.Space.trivalentPart ℂ Empty 2 := by
  rw [Jacobi.Diagram.cls_fin]
  exact Jacobi.Space.of_mem_trivalentPart ℂ 2 _

/-- Value. The class `[ι_1(Ž(U_f))]` of the unknot with any framing `f`, drawn as the hump: `-f`
times the empty graph plus `(f² + 2)/48` times the theta graph. -/
theorem iotaClass_unknot_framing (f : ℤ) :
    omega.iotaClass ℂ 1 (modifiedIntegral (omega.unknot f))
      = Jacobi.Space.Truncated.mk ℂ 1
        ((-(f : ℂ)) • 1 + (((f : ℂ) ^ 2 + 2) / 48) • Jacobi.Diagram.theta.cls ℂ) := by
  change Jacobi.Space.Truncated.mk ℂ 1
    (∑ d ∈ Finset.range 3,
      iota.withLoop ℂ (-2 * ((1 : ℕ) : ℂ)) 1 1 (modifiedIntegral (omega.unknot f) d)) = _
  congr 1
  have h1 : (modifiedIntegral (omega.unknot f) 1 : Space ℂ 1)
      = ((f : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) :=
    modifiedIntegral_knot_apply_one (omega.unknot f)
  have ha : algebraMap ℚ ℂ (1 / 6) = (1 / 6 : ℂ) := by norm_num
  have hb : algebraMap ℚ ℂ (-1 / 3) = (-1 / 3 : ℂ) := by norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    iota_eq_zero_of_mem_degree_zero ℂ _ 0 (modifiedIntegral (omega.unknot f) 0).2, h1,
    modifiedIntegral_unknot_apply_two, map_smul, map_sub, map_smul, map_smul,
    iota_one_theta, iota_one_side, iota_one_cross, ha, hb, zero_add, smul_smul, smul_smul,
    smul_smul, ← sub_smul]
  congr 2
  · norm_num
  · ring

/-- Value (lens spaces). The unknot with framing `f > 0` presents a lens space whose first
homology group has order `f`, and `Ω_1` of it is `f - (f - 1)(f - 2)/48 θ`, where `θ` is the
theta graph. -/
theorem omega_one_unknot_of_pos (f : ℤ) (hf : 0 < f) :
    omega 1 (omega.unknot f)
      = Jacobi.Space.Truncated.mk ℂ 1
        ((f : ℂ) • 1
          + (-(((f : ℂ) - 1) * ((f : ℂ) - 2) / 48)) • Jacobi.Diagram.theta.cls ℂ) := by
  have hθ := theta_mem_trivalentPart
  rw [omega_knot_pos 1 (omega.unknot f) hf,
    Ring.inverse_mul_eq_iff_eq_mul _ _ _ isUnit_iotaClass_unknot.1, iotaClass_unknot_framing,
    iotaClass_unknot 1 (by norm_num),
    Jacobi.Space.Truncated.mk_add_mul_mk_add ℂ (by norm_num) _ _
      (Submodule.smul_mem _ _ hθ) (Submodule.smul_mem _ _ hθ),
    smul_smul, smul_smul, ← add_smul]
  congr 2
  · congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- Value (lens spaces). For the unknot with framing `f < 0`, the mirror image of the unknot
with framing `-f`, `Ω_1` is `|f| + (|f| - 1)(|f| - 2)/48 θ`: the coefficient of the empty graph
is again the order of the first homology group, and the coefficient of the theta graph has the
opposite sign, as for the manifold with the opposite orientation. -/
theorem omega_one_unknot_of_neg (f : ℤ) (hf : f < 0) :
    omega 1 (omega.unknot f)
      = Jacobi.Space.Truncated.mk ℂ 1
        ((-(f : ℂ)) • 1
          + (((f : ℂ) + 1) * ((f : ℂ) + 2) / 48) • Jacobi.Diagram.theta.cls ℂ) := by
  have hθ := theta_mem_trivalentPart
  rw [omega_knot_neg 1 (omega.unknot f) hf,
    Ring.inverse_mul_eq_iff_eq_mul _ _ _ isUnit_iotaClass_unknot.2, iotaClass_unknot_framing,
    iotaClass_unknot (-1) (by norm_num),
    Jacobi.Space.Truncated.mk_add_mul_mk_add ℂ (by norm_num) _ _
      (Submodule.smul_mem _ _ hθ) (Submodule.smul_mem _ _ hθ),
    smul_smul, smul_smul, ← add_smul]
  congr 2
  · congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- Value. The unknot with framing `2` presents the real projective space, whose first homology
group has order two: `Ω_1` of it is twice the unit, with no theta graph. -/
theorem omega_one_unknot_two : omega 1 (omega.unknot 2) = 2 := by
  rw [omega_one_unknot_of_pos 2 (by norm_num)]
  have h : (((2 : ℤ) : ℂ)) • (1 : Jacobi.Space ℂ Empty)
      + (-((((2 : ℤ) : ℂ) - 1) * (((2 : ℤ) : ℂ) - 2) / 48)) • Jacobi.Diagram.theta.cls ℂ
        = 2 := by
    push_cast
    rw [sub_self, mul_zero, zero_div, neg_zero, zero_smul, add_zero,
      ← Algebra.algebraMap_eq_smul_one]
    exact map_ofNat _ 2
  rw [h, map_ofNat]

/-- Value. The unknot with framing `3` presents a lens space whose first homology group has
order three: `Ω_1` of it is `3 - θ/24`. -/
theorem omega_one_unknot_three :
    omega 1 (omega.unknot 3)
      = Jacobi.Space.Truncated.mk ℂ 1
        ((3 : ℂ) • 1 + (-(1 / 24 : ℂ)) • Jacobi.Diagram.theta.cls ℂ) := by
  rw [omega_one_unknot_of_pos 3 (by norm_num)]
  congr 3
  norm_num

/-- Value. For `n = 2` the class `[ι_2(Ž(U_ε))]` of the unknot with framing `ε = ±1`, drawn as
the hump, is the empty graph plus a combination of graphs with two and with four trivalent
vertices. The diagrams with fewer than two chords go to zero; the term of degree two of
`Ž(U_ε)` is `5/24 Θ² - 1/12 X`, and `ι_2` sends each of the diagrams `Θ²` and `X` to
`(-4)² + 2(-4) = 8` times the empty graph, a circle without vertices being `-4`, the relation
`O_2` of the source: the coefficient of the empty graph is `8 (5/24 - 1/12) = 1`. -/
theorem iotaClass_two_unknot (ε : ℤ) (hε : (ε : ℂ) ^ 2 = 1) :
    ∃ m₂ ∈ Jacobi.Space.trivalentPart ℂ Empty 2, ∃ m₄ ∈ Jacobi.Space.trivalentPart ℂ Empty 4,
      omega.iotaClass ℂ 2 (modifiedIntegral (omega.unknot ε))
        = Jacobi.Space.Truncated.mk ℂ 2 (1 + (m₂ + m₄)) := by
  obtain ⟨m₂, hm₂, m₄, hm₄, h⟩ := iota_two_sum ℂ (-2 * ((2 : ℕ) : ℂ))
    (modifiedIntegral (omega.unknot ε)) ((ε : ℂ) ^ 2 / 8 + 1 / 12) (-(1 / 12))
    (by rw [modifiedIntegral_unknot_apply_two, sub_eq_add_neg, neg_smul])
  refine ⟨m₂, hm₂, m₄, hm₄, ?_⟩
  change Jacobi.Space.Truncated.mk ℂ 2
    (∑ d ∈ Finset.range 5,
      iota.withLoop ℂ (-2 * ((2 : ℕ) : ℂ)) 2 1 (modifiedIntegral (omega.unknot ε) d)) = _
  rw [h, hε]
  congr 2
  convert one_smul ℂ (1 : Jacobi.Space ℂ Empty) using 2
  norm_num

/-- Value (the proof of Lemma 4.2 of the source). For every `n` the class of a diagram with `n`
chords on one circle is `(-2)^n n!` times the empty graph, whatever the diagram. -/
theorem iotaClass_of_length_eq (n : ℕ) {w : Fin 1 → List ℕ} (hw : IsCode w)
    (hl : (w 0).length = 2 * n) (z : Space.Completed ℂ 1)
    (hz : ∀ d, (z d : Space ℂ 1) = if d = n then Space.of ℂ (OnCircles.mk w hw) else 0) :
    omega.iotaClass ℂ n z = ((-2) ^ n * (n.factorial : ℂ)) • 1 := by
  rw [omega.iotaClass, Finset.sum_eq_single_of_mem n (Finset.mem_range.2 (by omega))
    fun d _ hd => by rw [hz, if_neg hd, map_zero], hz, if_pos rfl, iota_of_length_eq ℂ n hw hl,
    map_smul, map_one]

/-- Value. For every `n` the class `[ι_n(Ž(U))]` of the unknot with framing `ε` is `(-ε)^n` times
the empty graph plus a combination of graphs with trivalent vertices. -/
theorem exists_iotaClass_unknot (n : ℕ) (ε : ℤ) :
    ∃ m ∈ ⨆ j : ℕ, Jacobi.Space.trivalentPart ℂ Empty (j + 1),
      omega.iotaClass ℂ n (modifiedIntegral (omega.unknot ε)) =
        Jacobi.Space.Truncated.mk ℂ n ((-(ε : ℂ)) ^ n • 1 + m) :=
  exists_iotaClass_unknot_eq n ε

/-- Property (Lemma 3.6 of the source). For every `n` the classes `[ι_n(Ž(U_±))]` of the unknots
with framings `1` and `-1` are invertible, so that the powers in `Ω_n` are powers of true
inverses. -/
theorem isUnit_iotaClass_unknot_pos_and_neg (n : ℕ) :
    IsUnit (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot 1))) ∧
      IsUnit (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-1)))) :=
  ⟨LMO.isUnit_iotaClass_unknot n one_ne_zero, LMO.isUnit_iotaClass_unknot n (by decide)⟩

/-- Value. The unknots with framings `1` and `-1` present the 3-sphere, and for every `n` the
element `Ω_n` of each of them is the unit, as for the link without components. -/
theorem omega_unknot_pos_and_neg (n : ℕ) :
    omega n (omega.unknot 1) = 1 ∧ omega n (omega.unknot (-1)) = 1 := by
  constructor
  · rw [omega_knot_pos n (omega.unknot 1) (show (0 : ℤ) < 1 by norm_num)]
    exact Ring.inverse_mul_cancel _ (isUnit_iotaClass_unknot_pos_and_neg n).1
  · rw [omega_knot_neg n (omega.unknot (-1)) (show (-1 : ℤ) < 0 by norm_num)]
    exact Ring.inverse_mul_cancel _ (isUnit_iotaClass_unknot_pos_and_neg n).2

/-- Value. The unknot with framing `1` presents the 3-sphere, and `Ω_2` of it is the unit, as
for the link without components. -/
theorem omega_two_unknot_pos : omega 2 (omega.unknot 1) = 1 :=
  (omega_unknot_pos_and_neg 2).1

/-- Value. The unknot with framing `-1` presents the 3-sphere as well, and `Ω_2` of it is the
unit. -/
theorem omega_two_unknot_neg : omega 2 (omega.unknot (-1)) = 1 :=
  (omega_unknot_pos_and_neg 2).2

/-- Property. In `A(∅)/D_{>n}` the graphs with trivalent vertices are nilpotent, so a class
`[ι_n(z)]` that is the class of `c + m`, for a scalar `c` and a combination `m` of graphs with
vertices, is invertible exactly when `c` is not zero. -/
theorem isUnit_iotaClass_iff (n : ℕ) {k : ℕ} (z : ChordDiagram.Space.Completed ℂ k) {c : ℂ}
    {m : Jacobi.Space ℂ Empty} (hm : m ∈ ⨆ j : ℕ, Jacobi.Space.trivalentPart ℂ Empty (j + 1))
    (hz : omega.iotaClass ℂ n z = Jacobi.Space.Truncated.mk ℂ n (c • 1 + m)) :
    IsUnit (omega.iotaClass ℂ n z) ↔ c ≠ 0 := by
  rw [hz]
  exact Jacobi.Space.Truncated.isUnit_mk_smul_one_add_iff ℂ n c hm

/-- Joining to the circles series that begin with the diagram without chords does not change
the term of degree zero. -/
theorem foldr_connectedSum_apply_zero {k : ℕ} (a : Fin k → Space.Completed ℂ 1)
    (ha : ∀ i, (a i 0 : Space ℂ 1) = 1) (l : List (Fin k)) (x : Space.Completed ℂ k) :
    ((l.foldr (fun i y => Space.Completed.connectedSum i (a i) y) x) 0 : Space ℂ k) = x 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, Space.Completed.connectedSum_apply_zero, ha, Space.one_eq_of,
      Space.connectedSum_of_empty, ih]

/-- The integral `Ẑ` of every framed link, with any number of components, begins with the diagram
without chords. -/
theorem framedLinkIntegral_apply_zero {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    (framedLinkIntegral L 0 : Space ℂ k)
      = Space.of ℂ (OnCircles.mk (fun _ => []) isCode_empty) := by
  have hp0 : ∀ m : ℕ, ((Ring.inverse (framedIntegral hump 0) ^ m) 0 : Space ℂ 1) = 1 :=
    fun m => Space.Completed.pow_apply_zero nu_apply_zero m
  unfold framedLinkIntegral finalFramedIntegral
  rw [foldr_connectedSum_apply_zero _ (fun i => hp0 _)]
  unfold framedIntegral
  rw [foldr_connectedSum_apply_zero _ (fun i => FramedSanity.expTheta_apply_zero _),
    FramedSanity.toFramed_apply, integral_apply_zero, unframedSection_of_empty]

/-- Value. The modified integral of every framed link, with any number of components, begins
with the diagram without chords. -/
theorem modifiedIntegral_apply_zero {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    (modifiedIntegral L 0 : Space ℂ k)
      = Space.of ℂ (OnCircles.mk (fun _ => []) isCode_empty) := by
  unfold modifiedIntegral
  rw [foldr_connectedSum_apply_zero (fun _ => modifiedIntegral.nu) (fun _ => nu_apply_zero),
    framedLinkIntegral_apply_zero]

/-- Value (`n = 0`, which the source excludes). The class `[ι_0(z)]` of a series that begins
with the diagram without chords is the unit: only the term without chords counts, and `ι_0`
sends the diagram without chords to the empty graph. -/
theorem iotaClass_zero {k : ℕ} (z : Space.Completed ℂ k)
    (hz : (z 0 : Space ℂ k) = Space.of ℂ (OnCircles.mk (fun _ => []) isCode_empty)) :
    omega.iotaClass ℂ 0 z = 1 := by
  unfold omega.iotaClass iota
  rw [Nat.zero_mul, Finset.sum_range_one, hz, iota_zero_of_empty, map_one]

/-- Value (`n = 0`, which the source excludes). `Ω_0(L)` is the unit for every framed link `L`:
the three classes in the formula are the unit. -/
theorem omega_zero {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    omega 0 L = 1 := by
  unfold omega
  rw [iotaClass_zero _ (modifiedIntegral_apply_zero _),
    iotaClass_zero _ (modifiedIntegral_apply_zero _),
    iotaClass_zero _ (modifiedIntegral_apply_zero _), Ring.inverse_one, one_pow, one_pow,
    one_mul, one_mul]

/-- Property. `Ω_n` does not depend on the position of the link: framed links whose underlying links
are isotopic, component by component, and whose framing numbers agree have the same `Ω_n`. -/
theorem omega_eq_of_isotopic (n : ℕ) {k : ℕ}
    {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (h : L.toLink.IsotopicB L'.toLink) (hw : L.framing = L'.framing) : omega n L = omega n L' := by
  have hm : L.toSphere.toLink.linkingMatrix L.framing =
      L'.toSphere.toLink.linkingMatrix L'.framing := by
    ext i j
    by_cases hij : i = j
    · rw [hij, Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_self, hw]
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij, Knot.Link.linkingMatrix_apply_of_ne _ _ hij]
      exact (L.toLink.sphereLinkingNumber_toSphere i j).trans
        ((h.linkingNumber_eq i j).trans (L'.toLink.sphereLinkingNumber_toSphere i j).symm)
  unfold omega
  rw [hm, modifiedIntegral_eq_of_isotopic h hw]

open scoped TensorProduct in
/-- Property. The elements `Ω_n` are group-like (Proposition 4.1 of the source): the coproduct of
graphs, which sends the components of a graph to two sides in all ways, takes `Ω_{n₁ + n₂}(L)` to
`Ω_{n₁}(L) ⊗ Ω_{n₂}(L)`, for every framed link `L`. -/
theorem truncatedCoproduct_omega (n₁ n₂ : ℕ) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    FurtherNotions.GraphCoproduct.truncatedCoproduct ℂ n₁ n₂ (omega (n₁ + n₂) L) =
      omega n₁ L ⊗ₜ omega n₂ L :=
  FurtherNotions.GraphCoproduct.truncatedCoproduct_omega L n₁ n₂

/-- Value, outside Morse position. The circle of the horizontal plane, every point of which is
critical for the height, has for every framing the same `Ω_n` as the hump with this framing. -/
theorem omega_planeUnknot (n : ℕ) (ε : ℤ) :
    omega n (⟨Knot.unknot, fun _ => ε⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) = omega n (omega.unknot ε) :=
  omega_eq_of_isotopic n IntegralSanity.unknot_isotopic_hump rfl

/-- Property. For a link with two components of framing zero whose linking number is not zero,
the linking matrix has one positive and one negative eigenvalue, though no framing is positive
or negative: `Ω_n` is the class of `ι_n(Ž)` of the link divided by the classes of both unknots,
with framings `1` and `-1`. -/
theorem omega_of_framing_zero_of_linkingNumber_ne_zero (n : ℕ)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (hf : ∀ i, L.framing i = 0) (hl : L.toLink.linkingNumber 0 1 ≠ 0) :
    omega n L = Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot 1)))
      * Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-1))))
      * omega.iotaClass ℂ n (modifiedIntegral L) := by
  have hs := L.toSphere.toLink.linkingMatrix_isSymm L.framing
  have hl' : (L.toLink.linkingNumber 0 1 : ℝ) ≠ 0 := by exact_mod_cast hl
  obtain ⟨hp, hn⟩ : ((L.toSphere.toLink.linkingMatrix L.framing).map
        (Int.cast : ℤ → ℝ)).posInertia = 1 ∧
      ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia = 1 := by
    refine Matrix.posInertia_negInertia_of_card_two_of_det_neg ?_ (Fintype.card_fin 2) ?_
    · refine Matrix.IsHermitian.ext fun i j => ?_
      rw [Matrix.map_apply, Matrix.map_apply, hs.apply i j]
      simp
    · rw [Matrix.det_fin_two, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
        Matrix.map_apply, Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_self,
        hf, hf, Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1),
        Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
        Knot.Link.sphereLinkingNumber_symm _ 1 0]
      change ((0 : ℤ) : ℝ) * ((0 : ℤ) : ℝ)
        - ((L.toLink.toSphere.sphereLinkingNumber 0 1 : ℤ) : ℝ)
          * ((L.toLink.toSphere.sphereLinkingNumber 0 1 : ℤ) : ℝ) < 0
      rw [Knot.Link.sphereLinkingNumber_toSphere]
      have := mul_self_pos.2 hl'
      simp only [Int.cast_zero, mul_zero, zero_sub, neg_lt_zero]
      exact this
  unfold omega
  rw [hp, hn, pow_one, pow_one]

/-- Value. The Hopf link with both framings zero, whose linking number is `-1`: no framing is
positive or negative, but the linking matrix has eigenvalues `1` and `-1`, so `Ω_n` carries the
inverse classes of both unknots. -/
theorem omega_hopfLink_zero (n : ℕ) :
    omega n (⟨Knot.hopfLink, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
      = Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot 1)))
        * Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-1))))
        * omega.iotaClass ℂ n (modifiedIntegral (⟨Knot.hopfLink, fun _ => 0⟩ :
            Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)) := by
  refine omega_of_framing_zero_of_linkingNumber_ne_zero n _ (fun _ => rfl) ?_
  change Knot.hopfLink.linkingNumber 0 1 ≠ 0
  rw [Knot.Link.linkingNumber_hopfLink (by decide)]
  decide

/-- Joining to a circle a series that begins with the diagram without chords and has no term of
degree one adds, in degree two, its term of degree two joined to the term of degree zero. -/
theorem connectedSum_apply_two {k : ℕ} (i : Fin k) {a : Space.Completed ℂ 1}
    (h0 : (a 0 : Space ℂ 1) = 1) (h1 : (a 1 : Space ℂ 1) = 0) (x : Space.Completed ℂ k) :
    (Space.Completed.connectedSum i a x 2 : Space ℂ k)
      = x 2 + Space.connectedSum i (a 2 : Space ℂ 1) (x 0 : Space ℂ k) := by
  rw [Space.Completed.connectedSum_apply, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  dsimp only
  rw [h0, h1, Space.one_eq_of, Space.connectedSum_of_empty, map_zero, LinearMap.zero_apply,
    zero_add]

/-- Value (a link with two components, degree two). For every framed link with two components
the term of degree two of `Ž` is that of `Ẑ` plus the term of degree two of `ν` on each of the
two circles: `1/24` times the difference of the diagram with two chords side by side and the
diagram with two crossing chords on the first circle, and the same on the second circle. So `ν`
is joined along every component, not along the first one only. -/
theorem modifiedIntegral_two_components_apply_two
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :
    (modifiedIntegral L 2 : Space ℂ 2)
      = (framedLinkIntegral L 2 : Space ℂ 2)
        + (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1], []] (by decide))
            - Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1], []] (by decide)))
        + (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[], [0, 0, 1, 1]] (by decide))
            - Space.of ℂ (OnCircles.mk ![[], [0, 1, 0, 1]] (by decide))) := by
  have hν : ∀ i : Fin 2, Space.connectedSum i (modifiedIntegral.nu 2 : Space ℂ 1)
      (Space.of ℂ (OnCircles.mk (fun _ : Fin 2 => []) isCode_empty))
        = (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk
              (sumWords i ![[0, 0, 1, 1]] fun _ : Fin 2 => []) ((by decide : IsCode
                ![[0, 0, 1, 1]]).sumWords i isCode_empty))
            - Space.of ℂ (OnCircles.mk
              (sumWords i ![[0, 1, 0, 1]] fun _ : Fin 2 => []) ((by decide : IsCode
                ![[0, 1, 0, 1]]).sumWords i isCode_empty))) := by
    intro i
    rw [nu_apply_two, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
      Space.connectedSum_of_mk_eq_of, Space.connectedSum_of_mk_eq_of]
  have hl : List.finRange 2 = [0, 1] := rfl
  unfold modifiedIntegral
  rw [hl, List.foldr_cons, List.foldr_cons, List.foldr_nil,
    connectedSum_apply_two 0 nu_apply_zero nu_apply_one,
    connectedSum_apply_two 1 nu_apply_zero nu_apply_one,
    (connectedSum_apply_zero_one 1 nu_apply_zero nu_apply_one _).1,
    framedLinkIntegral_apply_zero, hν 0, hν 1]
  have e1 : OnCircles.mk (sumWords 0 ![[0, 0, 1, 1]] fun _ : Fin 2 => [])
      ((by decide : IsCode ![[0, 0, 1, 1]]).sumWords 0 isCode_empty)
        = OnCircles.mk ![[0, 0, 1, 1], []] (by decide) := by decide
  have e2 : OnCircles.mk (sumWords 0 ![[0, 1, 0, 1]] fun _ : Fin 2 => [])
      ((by decide : IsCode ![[0, 1, 0, 1]]).sumWords 0 isCode_empty)
        = OnCircles.mk ![[0, 1, 0, 1], []] (by decide) := by decide
  have e3 : OnCircles.mk (sumWords 1 ![[0, 0, 1, 1]] fun _ : Fin 2 => [])
      ((by decide : IsCode ![[0, 0, 1, 1]]).sumWords 1 isCode_empty)
        = OnCircles.mk ![[], [0, 0, 1, 1]] (by decide) := by decide
  have e4 : OnCircles.mk (sumWords 1 ![[0, 1, 0, 1]] fun _ : Fin 2 => [])
      ((by decide : IsCode ![[0, 1, 0, 1]]).sumWords 1 isCode_empty)
        = OnCircles.mk ![[], [0, 1, 0, 1]] (by decide) := by decide
  rw [e1, e2, e3, e4]
  abel

end InvariantSanity

end LMO

namespace Supplements.LMOInvariant

open scoped Manifold TensorProduct

open ChordDiagram Kontsevich

variable {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)

/-- **Property** (Theorem 1.2 of the source): `Ž` is group-like. The coproduct, which splits the
chords of a diagram into two sets in all ways, sends the term of degree `n` to the sum of the tensor
products of the terms of degrees `p` and `q` with `p + q = n`. -/
theorem comul_modifiedIntegral (n : ℕ) :
    ChordDiagram.comul ℂ k (LMO.modifiedIntegral L n : Space ℂ k) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (LMO.modifiedIntegral L p.1 : Space ℂ k) ⊗ₜ[ℂ] (LMO.modifiedIntegral L p.2 : Space ℂ k) :=
  FurtherNotions.GraphCoproduct.isComulSquare_modifiedIntegral L n

/-- Property: for the mirror image with the opposite framings the terms of odd degree of `Ž` are
negated. -/
theorem modifiedIntegral_mirror_apply (d : ℕ) :
    (LMO.modifiedIntegral ⟨L.toLink.mirror, fun i => -L.framing i⟩ d : Space ℂ k) =
      (-1 : ℂ) ^ d • (LMO.modifiedIntegral L d : Space ℂ k) :=
  congrArg (fun z : Space.Completed ℂ k => (z d : Space ℂ k)) (LMO.modifiedIntegral_mirror L)

/-- The element `ν` that is joined to the components is the notion `Kontsevich.nu`: each chord
diagram on the circle is read as a diagram with dashed graph on the circle. -/
theorem ofClosedSpace_nu (d : ℕ) :
    Jacobi.SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ d
      (Jacobi.ofCompletedChordSpace ℂ LMO.modifiedIntegral.nu)) = Kontsevich.nu.1 d := by
  rw [LMO.modifiedIntegral.nu,
    Jacobi.ofCompletedChordSpace_ringInverse ℂ FramedSanity.isUnit_framedIntegral_hump]
  exact (connSum_inverse_framedIntegral_eq hump 0 Kontsevich.nu.exists_inverse.choose_spec d).symm

end Supplements.LMOInvariant

end
