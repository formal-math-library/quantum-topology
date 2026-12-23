import Canon.LMO.Universal
import Canon.LMO.Invariant.Sanity
import Canon.Jacobi.BaseChange.Sanity
import Canon.Jacobi.Truncation.Sanity
import Canon.Kontsevich.Integral.Sanity
import Canon.Lemmas.LMO.OmegaSeries
import Canon.Lemmas.Kirby.SurgeryClosed
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryLensSpace
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.MorsePosition
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Knot.Standard
import Canon.Manifold.Orientation.Sphere

/-!
# Tests for the series `Ω` of Le, Murakami and Ohtsuki

* The part of degree `n` of a class in `A(∅)/D_{>n}`: for the class of `a + b θ` in
  `A(∅)/D_{>1}`, where `θ` is the theta graph, it is `b θ`; for the unit it is the empty graph
  when `n = 0` and zero when `n ≥ 1`.
* The terms of `Ω(M)`, computed from a Morse framed link `L` on which surgery gives `M`: the term
  of degree zero is the empty graph; for `n ≥ 1` the term of degree `n` is the part with `2n`
  vertices of any combination of graphs whose class is `Ω_n(L)`, so the index of a term is its
  degree and not its number of vertices. The series is invertible.
* Every framed link in `ℝ³` is a surgery presentation of a closed oriented 3-manifold, so the
  series is defined for every Morse framed link; and a manifold presented by a framed link is
  presented by a Morse framed link isotopic to it with the same framings, so the Morse position
  leaves out no manifold.
* There is a manifold obtained by surgery on the unknot with framing `3`; it is the lens space
  `L(3, 1)`, and the term of degree one of its series is `-θ/24`.
* `Ω(S³) = 1`, computed from the link without components.
* The unknot with framing `1` or `-1`, drawn as the hump, presents the 3-sphere too, and the
  terms of degree one and two of `Ω(S³)` computed from it vanish, as they must.
* Surgery on the unknot with framing `f ≠ 0` gives the lens space `L(|f|, 1)`, and the term of
  degree one of `Ω` of this manifold is `-(f - 1)(f - 2)/48 · θ` for `f > 0` and
  `(f + 1)(f + 2)/48 · θ` for `f < 0`; for `f = 3` it is `-θ/24`, so that `Ω` is not the unit
  series; for `f = 2` it vanishes; for `f = -3` it is `θ/24`, the opposite of the term for
  `f = 3`: `Ω` tells the lens space `L(3, 1)` from the 3-sphere and from the same space with the
  opposite orientation.
* For a manifold `M` presented by a Morse framed knot with framing `w`, `Ω_1` is `|w|` times the
  empty graph plus the term of degree one of `Ω(M)`; for `w = ±1` the element `Ω_1` is the series
  `Ω(M)` cut after its term of degree one.
* Isotopic Morse framed knots with the same framing give the same series.
* A series with rational coefficients is determined by the series `Ω(M)` that it gives when read
  with complex coefficients, and one that gives `Ω(S³)` is the unit series.
-/

noncomputable section

namespace LMO

namespace UniversalSanity

open scoped Manifold

open Jacobi

/-- The 3-sphere with its standard orientation, as a closed oriented 3-manifold. -/
def sphere : BordismB.ClosedOrientedManifold 3 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

/-- The framed link without components in `ℝ³`. -/
def emptyLink : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0 :=
  ⟨Knot.unlink 0, fun i => i.elim0⟩

section topPart

variable (R : Type*) [CommRing R]

/-- Value. The part of degree one of the class of `a + b θ` in `A(∅)/D_{>1}`, where `θ` is the
theta graph, is `b θ`. -/
theorem topPart_one_add_theta (a b : R) :
    omegaSeries.topPart R 1
        (Space.Truncated.mk R 1 (a • (1 : Space R Empty) + b • Diagram.theta.cls R)) =
      b • Diagram.theta.cls R := by
  rw [omegaSeries.topPart_mk, map_add, map_smul, map_smul,
    Space.vertexProj_of_mem_ne R (by norm_num : (0 : ℕ) ≠ 2 * 1) (Space.one_mem_trivalentPart R),
    smul_zero, zero_add,
    Space.vertexProj_of_mem R (2 * 1) (Space.cls_mem_trivalentPart R Diagram.theta)]

/-- Value. The part of degree `n ≥ 1` of the unit of `A(∅)/D_{>n}` vanishes. -/
theorem topPart_one_of_pos {n : ℕ} (hn : 0 < n) : omegaSeries.topPart R n 1 = 0 := by
  rw [← map_one (Space.Truncated.mk R n), omegaSeries.topPart_mk,
    Space.vertexProj_of_mem_ne R (by omega : (0 : ℕ) ≠ 2 * n) (Space.one_mem_trivalentPart R)]

/-- Value. The part of degree zero of the unit of `A(∅)/D_{>0}` is the empty graph. -/
theorem topPart_zero_one : omegaSeries.topPart R 0 1 = 1 := by
  rw [← map_one (Space.Truncated.mk R 0), omegaSeries.topPart_mk,
    Space.vertexProj_of_mem R (2 * 0) (Space.one_mem_trivalentPart R)]

/-- Non-example. The part of degree one is not the whole class: over the rationals the class of
`1 + θ` in `A(∅)/D_{>1}` does not vanish, and its part of degree one is `θ`, not `1 + θ`. -/
theorem topPart_one_add_theta_ne :
    omegaSeries.topPart ℚ 1
        (Space.Truncated.mk ℚ 1 ((1 : ℚ) • (1 : Space ℚ Empty) + (1 : ℚ) • Diagram.theta.cls ℚ)) ≠
      (1 : ℚ) • (1 : Space ℚ Empty) + (1 : ℚ) • Diagram.theta.cls ℚ := by
  rw [topPart_one_add_theta]
  intro h
  have h1 : (1 : ℚ) • (1 : Space ℚ Empty) = 0 := by
    have := congrArg (fun x => x - (1 : ℚ) • Diagram.theta.cls ℚ) h
    simpa using this.symm
  rw [one_smul] at h1
  exact Space.TruncationSanity.one_ne_zero_test ℚ h1

end topPart

section terms

variable (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
  (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse)
  (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation)

/-- Value. The series `Ω(M)` begins with the empty graph. -/
theorem component_zero :
    GradedCompletion.component (Space.degreePart ℂ) 0 (omegaSeries M L hL hM) = 1 := by
  rw [component_omegaSeries, if_pos rfl]

/-- The term of degree `n` of `Ω(M)`, for `n ≥ 1`, is the part of degree `n` of `Ω_n(L)`. -/
theorem component_eq_topPart {n : ℕ} (hn : 0 < n) :
    GradedCompletion.component (Space.degreePart ℂ) n (omegaSeries M L hL hM) =
      omegaSeries.topPart ℂ n (omega n L) := by
  rw [component_omegaSeries, if_neg (by omega)]

/-- Property. For `n ≥ 1` the part of degree `n` of `Ω(M)` is the part with `2n` trivalent
vertices of every combination of graphs whose class in `A(∅)/D_{>n}` is `Ω_n(L)`. -/
theorem component_eq_vertexProj {n : ℕ} (hn : 0 < n) (y : Space ℂ Empty)
    (hy : Space.Truncated.mk ℂ n y = omega n L) :
    GradedCompletion.component (Space.degreePart ℂ) n (omegaSeries M L hL hM) =
      Space.vertexProj ℂ Empty (2 * n) y := by
  rw [component_eq_topPart M L hL hM hn, ← hy, omegaSeries.topPart_mk]

/-- Property. The term of index `n` of the series `Ω(M)` is a combination of graphs with `2n`
trivalent vertices: the index is the degree, half the number of vertices. -/
theorem component_mem_trivalentPart (n : ℕ) :
    GradedCompletion.component (Space.degreePart ℂ) n (omegaSeries M L hL hM) ∈
      Space.trivalentPart ℂ Empty (2 * n) :=
  GradedCompletion.component_mem (𝒜 := Space.degreePart ℂ) n (omegaSeries M L hL hM)

/-- Property. The part of degree `n ≥ 1` of `Ω(M)` vanishes as soon as `Ω_n(L)` is the unit. -/
theorem component_of_omega_eq_one {n : ℕ} (hn : 0 < n) (h : omega n L = 1) :
    GradedCompletion.component (Space.degreePart ℂ) n (omegaSeries M L hL hM) = 0 := by
  rw [component_eq_topPart M L hL hM hn, h, topPart_one_of_pos ℂ hn]

/-- Property. The series `Ω(M)` is invertible in the completed algebra: it begins with the empty
graph. -/
theorem isUnit_omegaSeries : IsUnit (omegaSeries M L hL hM) :=
  GradedCompletion.isUnit_of_component_zero_eq_one _ (component_zero M L hL hM)

end terms

/-- Example. The series `Ω` is defined for every Morse framed link in `ℝ³`: the link is a surgery
presentation of a closed oriented 3-manifold `M`, and the series `Ω(M)` computed from it is
invertible. -/
theorem exists_omegaSeries {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (hL : L.toLink.IsMorse) :
    ∃ (M : BordismB.ClosedOrientedManifold 3)
      (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation),
      IsUnit (omegaSeries M L hL hM) := by
  obtain ⟨M, hM⟩ := Kirby.exists_closedOrientedManifold_isSurgery L
  exact ⟨M, hM, isUnit_omegaSeries M L hL hM⟩

/-- The link without components is a Morse link. -/
theorem isMorse_emptyLink : emptyLink.toLink.IsMorse := fun i => i.elim0

/-- The link without components is a surgery presentation of the 3-sphere with its standard
orientation. -/
theorem isSurgery_emptyLink :
    Kirby.IsSurgery emptyLink.toSphere sphere.carrier sphere.orientation :=
  Kirby.isSurgery_sphere_of_fin_zero _

/-- Value. The series `Ω` computed from a link without components is the unit series, the empty
graph alone. -/
theorem omegaSeries_of_fin_zero (M : BordismB.ClosedOrientedManifold 3)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (hL : L.toLink.IsMorse)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) : omegaSeries M L hL hM = 1 := by
  refine GradedCompletion.ext fun n => ?_
  rw [GradedCompletion.component_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [if_pos rfl]
    exact component_zero M L hL hM
  · rw [if_neg (by omega),
      component_of_omega_eq_one M L hL hM hn (InvariantSanity.omega_empty n L)]

/-- Value. `Ω(S³) = 1`: surgery on the link without components gives the 3-sphere, and the
series computed from it is the unit series. -/
theorem omegaSeries_sphere :
    omegaSeries sphere emptyLink isMorse_emptyLink isSurgery_emptyLink = 1 :=
  omegaSeries_of_fin_zero _ _ _ _

/-- The unknot with framing `ε`, drawn as the hump, is a Morse link. -/
theorem isMorse_unknot (ε : ℤ) : (omega.unknot ε).toLink.IsMorse :=
  Kontsevich.IntegralSanity.isMorse_hump

/-- Surgery on isotopic links of the 3-sphere with the same framings gives the same manifolds. -/
theorem isSurgery_of_isotopic {k : ℕ} {f : Fin k → ℤ}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hiso : K.IsotopicB K') {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
    {o : Manifold.Orientation (𝓡 3) N}
    (h0 : Kirby.IsSurgery (⟨K, f⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) N o) :
    Kirby.IsSurgery (⟨K', f⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) N o := by
  obtain ⟨hN, T, hT, h, g, hg, hsm, hor⟩ := h0
  have hiso' : ((K.sublink (Equiv.refl (Fin k)).toEmbedding).reorient
      fun _ => false).IsotopicB K' := by
    have h1 : ((K.sublink (Equiv.refl (Fin k)).toEmbedding).reorient fun _ => false) = K := by
      ext i t
      rfl
    rw [h1]
    exact hiso
  obtain ⟨T', hT', h', g', hg', hsm', hor'⟩ :=
    Kirby.Trace.exists_tube_of_isotopic T (Equiv.refl _) (fun _ => false) hiso' o h g hg hsm hor
  exact ⟨hN, T', fun i => (hT' i).trans (hT _), h', g', hg', hsm', hor'⟩

/-- Property. The Morse position leaves out no manifold: a manifold `M` obtained by surgery on
a framed link in `ℝ³` is obtained by surgery on a Morse framed link, isotopic to the first with
the same framings, and the series `Ω(M)` is computed from that link. -/
theorem exists_isMorse_omegaSeries (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) :
    ∃ (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL' : L'.toLink.IsMorse)
      (hM' : Kirby.IsSurgery L'.toSphere M.carrier M.orientation),
      L'.framing = L.framing ∧ L.toLink.IsotopicB L'.toLink ∧
        IsUnit (omegaSeries M L' hL' hM') := by
  obtain ⟨K, hiso, hK⟩ := L.toLink.exists_isotopic_isMorse
  have hM' : Kirby.IsSurgery (⟨K, L.framing⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k).toSphere M.carrier M.orientation :=
    isSurgery_of_isotopic (Knot.Link.isotopic_toSphere_iff.2 hiso) hM
  exact ⟨⟨K, L.framing⟩, hK, hM', rfl, hiso, isUnit_omegaSeries M _ hK hM'⟩

/-- The hump, seen in the 3-sphere, is isotopic to the great circle. -/
theorem greatCircle_isotopic_hump :
    Knot.SphereTube.greatCircle.IsotopicB (omega.unknot 0).toSphere.toLink := by
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
  exact Knot.Link.isotopic_toSphere_iff.2 Kontsevich.IntegralSanity.unknot_isotopic_hump

/-- The unknot with framing `1` or `-1`, drawn as the hump, is a surgery presentation of the
3-sphere with its standard orientation. -/
theorem isSurgery_unknot {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    Kirby.IsSurgery (omega.unknot ε).toSphere sphere.carrier sphere.orientation :=
  isSurgery_of_isotopic greatCircle_isotopic_hump (Kirby.isSurgery_greatCircle hε)

/-- Value through a second presentation of the 3-sphere (Lemma 4.3 of the source in low degrees).
The unknot with framing `ε = ±1`, drawn as the hump, is a Morse link and a surgery presentation
of the 3-sphere, as is the link without components. The series `Ω(S³)` computed from it has the
terms of degree one and two of the unit series, the value computed from the link without
components: they vanish. -/
theorem omegaSeries_unknot {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    GradedCompletion.component (Space.degreePart ℂ) 1
        (omegaSeries sphere (omega.unknot ε) (isMorse_unknot ε) (isSurgery_unknot hε)) = 0 ∧
      GradedCompletion.component (Space.degreePart ℂ) 2
        (omegaSeries sphere (omega.unknot ε) (isMorse_unknot ε) (isSurgery_unknot hε)) = 0 := by
  refine ⟨?_, ?_⟩
  · refine component_of_omega_eq_one (n := 1) _ _ _ _ one_pos ?_
    rcases hε with rfl | rfl
    · exact InvariantSanity.omega_unknot_pos
    · exact InvariantSanity.omega_unknot_neg
  · refine component_of_omega_eq_one (n := 2) _ _ _ _ two_pos ?_
    rcases hε with rfl | rfl
    · exact InvariantSanity.omega_two_unknot_pos
    · exact InvariantSanity.omega_two_unknot_neg

section lens

variable (M : BordismB.ClosedOrientedManifold 3)

/-- Example. A manifold obtained by surgery on the unknot with framing `f ≠ 0`, drawn as the
hump, is homeomorphic to the lens space `L(|f|, 1)`. -/
theorem nonempty_homeomorph_lensSpace {f : ℤ} (hf : f ≠ 0)
    (hM : Kirby.IsSurgery (omega.unknot f).toSphere M.carrier M.orientation) :
    Nonempty (Manifold3.LensSpace f.natAbs 1 ≃ₜ M.carrier) :=
  Kirby.IsSurgery.nonempty_homeomorph_lensSpace_natAbs hf
    (isSurgery_of_isotopic greatCircle_isotopic_hump.symm hM)

/-- Value. For a manifold `M` obtained by surgery on the unknot with framing `f > 0`, the lens
space `L(f, 1)`, the term of degree one of `Ω(M)` is `-(f - 1)(f - 2)/48` times the theta
graph. -/
theorem component_one_unknot_of_pos (f : ℤ) (hf : 0 < f)
    (hM : Kirby.IsSurgery (omega.unknot f).toSphere M.carrier M.orientation) :
    GradedCompletion.component (Space.degreePart ℂ) 1
        (omegaSeries M (omega.unknot f) (isMorse_unknot f) hM) =
      (-(((f : ℂ) - 1) * ((f : ℂ) - 2) / 48)) • Diagram.theta.cls ℂ := by
  rw [component_eq_topPart (n := 1) _ _ _ _ one_pos,
    InvariantSanity.omega_one_unknot_of_pos f hf, topPart_one_add_theta]

/-- Value. For a manifold `M` obtained by surgery on the unknot with framing `f < 0` the term of
degree one of `Ω(M)` is `(f + 1)(f + 2)/48` times the theta graph. -/
theorem component_one_unknot_of_neg (f : ℤ) (hf : f < 0)
    (hM : Kirby.IsSurgery (omega.unknot f).toSphere M.carrier M.orientation) :
    GradedCompletion.component (Space.degreePart ℂ) 1
        (omegaSeries M (omega.unknot f) (isMorse_unknot f) hM) =
      (((f : ℂ) + 1) * ((f : ℂ) + 2) / 48) • Diagram.theta.cls ℂ := by
  rw [component_eq_topPart (n := 1) _ _ _ _ one_pos,
    InvariantSanity.omega_one_unknot_of_neg f hf, topPart_one_add_theta]

/-- Value. For a manifold `M` obtained by surgery on the unknot with framing `3`, the lens space
`L(3, 1)`, the term of degree one of `Ω(M)` is `-θ/24`. -/
theorem component_one_unknot_three
    (hM : Kirby.IsSurgery (omega.unknot 3).toSphere M.carrier M.orientation) :
    GradedCompletion.component (Space.degreePart ℂ) 1
        (omegaSeries M (omega.unknot 3) (isMorse_unknot 3) hM) =
      (-(1 / 24 : ℂ)) • Diagram.theta.cls ℂ := by
  rw [component_one_unknot_of_pos M 3 (by norm_num)]
  congr 1
  push_cast
  norm_num

/-- Example. There is a closed oriented 3-manifold obtained by surgery on the unknot with
framing `3`, drawn as the hump; it is homeomorphic to the lens space `L(3, 1)`, and the term of
degree one of its series `Ω` is `-θ/24`. -/
theorem exists_omegaSeries_unknot_three :
    ∃ (M : BordismB.ClosedOrientedManifold 3)
      (hM : Kirby.IsSurgery (omega.unknot 3).toSphere M.carrier M.orientation),
      Nonempty (Manifold3.LensSpace 3 1 ≃ₜ M.carrier) ∧
        GradedCompletion.component (Space.degreePart ℂ) 1
            (omegaSeries M (omega.unknot 3) (isMorse_unknot 3) hM) =
          (-(1 / 24 : ℂ)) • Diagram.theta.cls ℂ := by
  obtain ⟨M, hM⟩ := Kirby.exists_closedOrientedManifold_isSurgery (omega.unknot 3)
  exact ⟨M, hM, nonempty_homeomorph_lensSpace M (f := 3) (by norm_num) hM,
    component_one_unknot_three M hM⟩

/-- Non-example. The series `Ω` of a manifold obtained by surgery on the unknot with framing `3`
is not the unit series: `Ω` tells the lens space `L(3, 1)` from the 3-sphere. -/
theorem omegaSeries_unknot_three_ne_one
    (hM : Kirby.IsSurgery (omega.unknot 3).toSphere M.carrier M.orientation) :
    omegaSeries M (omega.unknot 3) (isMorse_unknot 3) hM ≠ 1 := by
  intro h
  have h2 := component_one_unknot_three M hM
  rw [h, GradedCompletion.component_one, if_neg (by norm_num)] at h2
  rcases smul_eq_zero.mp h2.symm with h3 | h3
  · norm_num at h3
  · exact cls_theta_ne_zero ℂ h3

/-- Value. For a manifold `M` obtained by surgery on the unknot with framing `2`, the real
projective space, the term of degree one of `Ω(M)` vanishes. -/
theorem component_one_unknot_two
    (hM : Kirby.IsSurgery (omega.unknot 2).toSphere M.carrier M.orientation) :
    GradedCompletion.component (Space.degreePart ℂ) 1
        (omegaSeries M (omega.unknot 2) (isMorse_unknot 2) hM) = 0 := by
  rw [component_one_unknot_of_pos M 2 (by norm_num)]
  have h : (-((((2 : ℤ) : ℂ) - 1) * (((2 : ℤ) : ℂ) - 2) / 48)) = 0 := by
    push_cast
    norm_num
  rw [h, zero_smul]

/-- Value. For a manifold `M` obtained by surgery on the unknot with framing `-3`, the lens space
`L(3, 1)` with the opposite orientation, the term of degree one of `Ω(M)` is `θ/24`, the opposite
of the term for the framing `3`. -/
theorem component_one_unknot_neg_three
    (hM : Kirby.IsSurgery (omega.unknot (-3)).toSphere M.carrier M.orientation) :
    GradedCompletion.component (Space.degreePart ℂ) 1
        (omegaSeries M (omega.unknot (-3)) (isMorse_unknot (-3)) hM) =
      (1 / 24 : ℂ) • Diagram.theta.cls ℂ := by
  rw [component_one_unknot_of_neg M (-3) (by norm_num)]
  congr 1
  push_cast
  norm_num

/-- Non-example. The series `Ω` of the manifolds obtained by surgery on the unknots with framings
`3` and `-3` are different: `Ω` tells the lens space `L(3, 1)` from the same space with the
opposite orientation. -/
theorem omegaSeries_unknot_three_ne_neg_three (M' : BordismB.ClosedOrientedManifold 3)
    (hM : Kirby.IsSurgery (omega.unknot 3).toSphere M.carrier M.orientation)
    (hM' : Kirby.IsSurgery (omega.unknot (-3)).toSphere M'.carrier M'.orientation) :
    omegaSeries M (omega.unknot 3) (isMorse_unknot 3) hM ≠
      omegaSeries M' (omega.unknot (-3)) (isMorse_unknot (-3)) hM' := by
  intro h
  have h2 := component_one_unknot_three M hM
  rw [h, component_one_unknot_neg_three M' hM'] at h2
  have h3 : ((1 / 12 : ℂ)) • Diagram.theta.cls ℂ = 0 := by
    have h4 : (1 / 24 : ℂ) • Diagram.theta.cls ℂ - (-(1 / 24 : ℂ)) • Diagram.theta.cls ℂ = 0 :=
      sub_eq_zero.mpr h2
    rw [← sub_smul] at h4
    have h6 : (1 / 24 : ℂ) - (-(1 / 24 : ℂ)) = 1 / 12 := by norm_num
    rwa [h6] at h4
  rcases smul_eq_zero.mp h3 with h5 | h5
  · norm_num at h5
  · exact cls_theta_ne_zero ℂ h5

end lens

section knots

variable (M : BordismB.ClosedOrientedManifold 3)
  (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hL : L.toLink.IsMorse)
  (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation)

/-- Value (Lemma 4.7 of the source for a framed knot). For a manifold `M` obtained by surgery on
a Morse framed knot with framing `w`, the element `Ω_1` is `|w|` times the empty graph plus the
term of degree one of `Ω(M)`: the series `Ω(M)` carries all of `Ω_1` but its term of degree zero,
which is the order of the first homology group of `M` when `w ≠ 0`. -/
theorem omega_one_knot :
    omega 1 L =
      Space.Truncated.mk ℂ 1 (((|L.framing 0| : ℤ) : ℂ) • 1 +
        GradedCompletion.component (Space.degreePart ℂ) 1 (omegaSeries M L hL hM)) := by
  obtain ⟨y, hy, e⟩ := InvariantSanity.omega_one_knot L
  have hy' : Space.vertexProj ℂ Empty (2 * 1) (((|L.framing 0| : ℤ) : ℂ) • 1 + y) = y := by
    rw [map_add, map_smul,
      Space.vertexProj_of_mem_ne ℂ (by norm_num : (0 : ℕ) ≠ 2 * 1) (Space.one_mem_trivalentPart ℂ),
      smul_zero, zero_add, Space.vertexProj_of_mem ℂ (2 * 1) hy]
  rw [component_eq_vertexProj (n := 1) M L hL hM one_pos _ e.symm, hy']
  exact e

/-- Value (Lemma 4.6 (1) of the source in degree one). For a manifold `M` obtained by surgery on
a Morse framed knot with framing `1` or `-1`, an integral homology sphere, the element `Ω_1` is
the series `Ω(M)` cut after its term of degree one. -/
theorem truncate_omegaSeries_knot (hw : |L.framing 0| = 1) :
    Space.TruncationSanity.truncate ℂ 1 (omegaSeries M L hL hM) = omega 1 L := by
  rw [omega_one_knot M L hL hM, hw]
  unfold Space.TruncationSanity.truncate
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, component_zero M L hL hM, Int.cast_one,
    one_smul]

/-- Property. Isotopic Morse framed knots with the same framing give the same series `Ω`: the
series does not depend on the Morse position of the knot. -/
theorem omegaSeries_knot_eq_of_isotopic_test (M' : BordismB.ClosedOrientedManifold 3)
    (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hL' : L'.toLink.IsMorse)
    (hM' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation)
    (h : L.toLink.IsotopicB L'.toLink) (hf : L'.framing = L.framing) :
    omegaSeries M L hL hM = omegaSeries M' L' hL' hM' :=
  omegaSeries_knot_eq_of_isotopic hL hL' hM hM' h hf

end knots

section rational

variable (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
  (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse)
  (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation)

/-- Property. A formal series with rational coefficients is determined by the series `Ω(M)` that
it gives when it is read with complex coefficients: the rational form of `Ω(M)` is unique. -/
theorem eq_of_baseChange_eq_omegaSeries (z z' : Space.Completed ℚ)
    (hz : Space.Completed.baseChange (algebraMap ℚ ℂ) z = omegaSeries M L hL hM)
    (hz' : Space.Completed.baseChange (algebraMap ℚ ℂ) z' = omegaSeries M L hL hM) : z = z' :=
  Space.BaseChangeSanity.baseChange_rat_complex_injective (hz.trans hz'.symm)

/-- Value. A formal series with rational coefficients that gives, when it is read with complex
coefficients, the series `Ω(S³)` computed from the link without components is the unit series:
the rational form of `Ω(S³)` is `1`. -/
theorem eq_one_of_baseChange_eq_omegaSeries (z : Space.Completed ℚ)
    (hz : Space.Completed.baseChange (algebraMap ℚ ℂ) z =
      omegaSeries sphere emptyLink isMorse_emptyLink isSurgery_emptyLink) : z = 1 := by
  apply Space.BaseChangeSanity.baseChange_rat_complex_injective
  rw [hz, omegaSeries_sphere, map_one]

end rational

end UniversalSanity

end LMO

end
