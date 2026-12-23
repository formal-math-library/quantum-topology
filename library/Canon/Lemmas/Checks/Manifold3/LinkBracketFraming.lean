/-
The alternating sum of a link with framings `±1` in an integral homology sphere.
-/
import Canon.Lemmas.Checks.HomologySphereFraming
import Canon.Lemmas.Checks.Manifold3.LinkBracket
import Canon.Lemmas.Knot.TubeAmbientFraming
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold3.SurgeryTubeChange

/-!
# The alternating sum of a framed link in an integral homology sphere

Ohtsuki (Problems on invariants, page 145) takes the alternating sum `[M, L]` of an algebraically
split link `L` with framings `±1` in an integral homology sphere `M`.  The definition
`Manifold3.IsLinkBracket` takes a tube around `L` in place of the framings.  This file shows that
the sum depends on the framings alone, and that every such framed link has exactly one.

## Main results

* `Checks.LinkBracket.exists_diffeomorph_of_hasFraming`: tubes with the same framings correspond
  under a diffeomorphism.
* `Checks.LinkBracket.isTubeSurgery_of_eqOn`: surgery on a sublink follows a change of tube.
* `Checks.LinkBracket.existsUnique_isLinkBracket`: the alternating sum of a framed link.
* `Checks.LinkBracket.exists_isLinkBracket_iff_eq_sum`: its terms are the results of surgery with
  coefficients `±1` on the sublinks.
-/

open scoped Manifold ContDiff
open Manifold3

namespace Checks.LinkBracket

/-- **Uniqueness of framed tubes in an integral homology sphere.**  Two tubes of a link that
preserve orientation and have the same framings correspond under an orientation-preserving
diffeomorphism on their solid tori, as parametrized. -/
theorem exists_diffeomorph_of_hasFraming {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : IsIntegralHomologySphere (𝓡 3) M) {o : Manifold.Orientation (𝓡 3) M} {d : ℕ}
    {L : Knot.Link (𝓡 3) M d} {A B : Knot.Tube L} (hA : A.PreservesOrientation o)
    (hB : B.PreservesOrientation o) {f : Fin d → ℤ} (fA : ∀ i, A.HasFraming i (f i))
    (fB : ∀ i, B.HasFraming i (f i)) :
    ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o Ξ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A i (t, w)) = B i (t, w) :=
  have := hM.2.1
  Knot.Tube.exists_diffeomorph_of_hasFraming hA hB
    (B.zpow_meridianHomology_injective_of_isIntegralHomologySphere hM o) fA fB

/-- **Surgery on a sublink follows a change of tube.** -/
theorem isTubeSurgery_of_eqOn {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} {d : ℕ} {L : Knot.Link (𝓡 3) M d} {A B : Knot.Tube L}
    (hA : A.PreservesOrientation o) (Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hΞo : o.Preserves o Ξ)
    (hΞ : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A i (t, w)) = B i (t, w)) {s : Finset (Fin d)}
    (h : Clasper.IsTubeSurgery o (fun i : s => B i) oN) :
    Clasper.IsTubeSurgery o (fun i : s => A i) oN := by
  obtain ⟨c, e, L', T', hT', hS⟩ := h
  refine ⟨c, e, _, A.sublink (e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩),
    fun _ => rfl, hS.of_eqOn_closedBall (fun j => hA _) Ξ hΞo fun j t w hw => ?_⟩
  rw [hT']
  exact hΞ _ t w hw

/-- **The alternating sum `[M, L]` of a framed link.**  An algebraically split link in an integral
homology sphere, with a framing `1` or `-1` on each component, has exactly one alternating sum,
whatever solid tori give the framings. -/
theorem existsUnique_isLinkBracket (R : Type*) [CommRing R] {d : ℕ}
    {M : BordismB.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) M.carrier d}
    (hL : IsAlgebraicallySplit L) (ε : Fin d → ℤˣ) :
    ∃! x : HomologySphereClass →₀ R, ∃ T : Knot.Tube L,
      (∀ i, T.HasFraming i (ε i)) ∧ IsLinkBracket R T x := by
  obtain ⟨T₀⟩ := L.nonempty_tube_of_compactSpace M.orientation
  obtain ⟨c, hc⟩ := T₀.exists_conjOn_preserves M.orientation
  choose k hk _ using fun i => Checks.HomologySphereFraming.existsUnique_hasFraming hL.1
    M.orientation (T₀.conjOn c) i
  have hf : ∀ i, ((T₀.conjOn c).twist fun i => ε i - k i).HasFraming i (ε i) := fun i => by
    have h := ((T₀.conjOn c).hasFraming_twist_iff (fun i => ε i - k i) i (k i)).2 (hk i)
    rwa [add_sub_cancel] at h
  obtain ⟨x, hx⟩ := (exists_isLinkBracket_iff R hL ⟨ε, hf⟩).2 fun i =>
    Knot.Tube.twist_preserves _ (hc i)
  refine ⟨x, ⟨_, hf, hx⟩, fun y ⟨T, hT, hy⟩ => ?_⟩
  have hA := (exists_isLinkBracket_iff R hL ⟨ε, hf⟩).1 ⟨x, hx⟩
  obtain ⟨Ξ, hΞo, hΞ⟩ := exists_diffeomorph_of_hasFraming hL.1 hA
    ((exists_isLinkBracket_iff R hL ⟨ε, hT⟩).1 ⟨y, hy⟩) hf hT
  obtain ⟨W, hW, hS, rfl⟩ := hx
  obtain ⟨W', hW', hS', rfl⟩ := hy
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show HomologySphereClass.mk (W' s) (hW' s) = HomologySphereClass.mk (W s) (hW s) from
    Quot.sound ((isTubeSurgery_of_eqOn hA Ξ hΞo hΞ (hS' s)).diffeomorphic (hS s))]

/-- **The alternating sum, term by term.**  Let `L` be an algebraically split link in an integral
homology sphere `M` with a framing `ε i = ±1` on each component, and for every set `s` of
components let `W s` be a result of surgery with coefficients `ε i` on the sublink of these
components.  Then `[M, L]` is the sum of the terms `(-1) ^ #s [W s]`. -/
theorem exists_isLinkBracket_iff_eq_sum (R : Type*) [CommRing R] {d : ℕ}
    {M : BordismB.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) M.carrier d}
    (hL : IsAlgebraicallySplit L) (ε : Fin d → ℤˣ)
    {W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3}
    (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier)
    (hS : ∀ s : Finset (Fin d), ∃ T : Knot.Tube (L.sublink (s.orderEmbOfFin rfl).toEmbedding),
      T.IsZeroFramed ∧ IsOrientedDehnSurgery M.orientation T
        (fun j => ε (s.orderEmbOfFin rfl j)) (fun _ => 1) (W s).orientation)
    {x : HomologySphereClass →₀ R} :
    (∃ T : Knot.Tube L, (∀ i, T.HasFraming i (ε i)) ∧ IsLinkBracket R T x) ↔
      x = ∑ s : Finset (Fin d),
        (-1 : R) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1 := by
  obtain ⟨x₀, ⟨T, hT, hx₀⟩, huniq⟩ := existsUnique_isLinkBracket R hL ε
  have hTo := (exists_isLinkBracket_iff R hL ⟨ε, hT⟩).1 ⟨x₀, hx₀⟩
  have hsum : IsLinkBracket R T (∑ s : Finset (Fin d),
      (-1 : R) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1) := by
    refine ⟨W, hW, fun s => ?_, rfl⟩
    obtain ⟨A, hA, hAS⟩ := hS s
    have hB : IsOrientedDehnSurgery M.orientation
        (A.twist fun j => (ε (s.orderEmbOfFin rfl j) : ℤ)) (fun _ => 0) (fun _ => 1)
        (W s).orientation := IsOrientedDehnSurgery.twist (by simpa using hAS)
    obtain ⟨Ξ, hΞo, hΞ⟩ := exists_diffeomorph_of_hasFraming hL.1
      (A := T.sublink (s.orderEmbOfFin rfl).toEmbedding) (fun j => hTo _) hB.2.1
      (f := fun j => (ε (s.orderEmbOfFin rfl j) : ℤ)) (fun j => hT _) fun j => by
        have h := (A.hasFraming_twist_iff (fun j => (ε (s.orderEmbOfFin rfl j) : ℤ)) j 0).2
          (A.isZeroFramed_iff_forall_hasFraming_zero.1 hA j)
        rwa [zero_add] at h
    exact ⟨s.card, (s.orderIsoOfFin rfl).toEquiv, _, T.sublink _, fun _ => rfl,
      hB.of_eqOn_closedBall (fun j => hTo _) Ξ hΞo hΞ⟩
  refine ⟨fun h => (huniq x h).trans (huniq _ ⟨T, hT, hsum⟩).symm, ?_⟩
  rintro rfl
  exact ⟨T, hT, hsum⟩

end Checks.LinkBracket
