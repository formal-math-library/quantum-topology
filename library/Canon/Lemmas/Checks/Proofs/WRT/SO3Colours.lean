/-
The SO(3) invariant with all colours and with the even colours.
-/
import Canon.Bridge.Proofs.Export.Invariant.SO3KirbyMelvin
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.WRT.OddLevelPair
import Canon.WRT.Pair
import Canon.WRT.SO3

/-!
# The two forms of the SO(3) invariant

For odd `r` Detcherry, Kalfagianni and Yang colour a surgery link by the even colours.
`WRT.IsSO3Value` colours it by all colours, as Lickorish does, and divides by two for every
component.  On every surgery diagram the two numbers are the same, so the invariant is that of a
manifold without a link in it, `WRT.IsPairValue`, at `A = exp(π i / r)`.

## Main results

* `Checks.SO3Colours.diagramValue_eq_pairDiagramValue`: the two numbers of a diagram.
* `Checks.SO3Colours.isSO3Value_iff_isPairValue`: the two invariants of a manifold.
-/

open scoped Manifold ContDiff

namespace Checks.SO3Colours

open WRT

/-- The number of a surgery diagram on which no component is left as a link. -/
theorem pairDiagramValue_true (p : ℕ) (A : ℂˣ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) :
    pairDiagramValue p A D o f (fun _ => true) =
      eta p A ^ (1 + Fintype.card D.Component) *
        kappa p A ^ (-((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature) *
          colouredSum A (levelColours p) D o f := by
  have e : {a : D.Component // (fun _ => true) a = true} ≃ D.Component :=
    Equiv.subtypeUnivEquiv fun _ => rfl
  unfold pairDiagramValue
  rw [Fintype.card_congr e]
  congr 3
  exact congrArg _ (Matrix.signature_reindex (Equiv.subtypeUnivEquiv fun _ => rfl).symm
    ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)))

variable {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r)

include hr h3 in
/-- **All colours and the even colours give one number** on every diagram of a framed link. -/
theorem diagramValue_eq_pairDiagramValue {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {D : Diagram.PD} {o : D.Orientation} {f : D.Component → ℤ}
    (hD : D.IsFramedDiagramOfSphere o f L) :
    IsSO3Value.diagramValue r D o f =
      pairDiagramValue r (IsSO3Value.root r) D o f fun _ => true := by
  have ha := IsSO3Value.isPrimitiveRoot_root (r := r) h3
  have hA : ((IsSO3Value.root r : ℂˣ) : ℂ) = Complex.exp (Real.pi * Complex.I / r) := rfl
  obtain ⟨F, e, D', -, -, -, hn, h1, h2, -, -⟩ :=
    Export.SO3Colours.exists_colouredSum_eq_evenKirbyBracket hr h3 ha hD
  rw [← h1, ← Export.SO3Colours.colouredSum_levelColours hr h3 ha hD, ← hn] at h2
  have h4 := eta_mul_colouredStabilizer_levelColours hr h3 _ hA 1
  have h5 : eta r (IsSO3Value.root r) = 2 * IsSO3Value.mu r := by
    rw [eta_of_coe_eq hr _ hA]
    push_cast [IsSO3Value.mu]
    ring
  rw [pairDiagramValue_true, IsSO3Value.diagramValue, h2, kappa, h4, h5]
  push_cast [IsSO3Value.mu]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {z : ℂ}

/-- Without a link the values of a pair are the numbers of the surgery diagrams. -/
theorem isPairValue_empty_iff_isSurgeryDiagram {p : ℕ} {A : ℂˣ} :
    IsPairValue p A M o (∅ : Skein.FramedLink I M) z ↔
      ∃ (D : Diagram.PD) (o' : D.Orientation) (f : D.Component → ℤ),
        IsSurgeryDiagram D o' f M o ∧ z = pairDiagramValue p A D o' f fun _ => true := by
  constructor
  · rintro ⟨D, o', f, c, ⟨k, l, L, T, e, g, hfr, ⟨he, K, P, comp, par, h1, h2, h3, h4, h5⟩, hc,
      ⟨h, ha, hb, hcc⟩, hΛ⟩, hz⟩
    obtain rfl : l = 0 := by
      by_contra hl
      exact hΛ.symm.subset (Set.mem_image_of_mem g
        ⟨⟨0, Nat.pos_of_ne_zero hl⟩, 0, 0, by simp, rfl⟩)
    exact ⟨D, o', f, ⟨k, L, ⟨K, P, comp, par, Equiv.ofBijective e he, h1, h2, h3, h4, h5⟩,
      inferInstance, T, hfr, h, g, ha, hb, hcc⟩,
      by rw [hz, show c = fun _ => true from funext fun a => (hc a).2 ⟨e a, rfl⟩]⟩
  · rintro ⟨D, o', f, ⟨n, L, ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩, -, T, hfr, h, g, ha,
      hb, hc⟩, rfl⟩
    refine ⟨D, o', f, fun _ => true, ⟨n, 0, L, T, e, g, hfr,
      ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hc⟩, ?_⟩, rfl⟩
    simp [Skein.bandSet]

/-- **The SO(3) invariant is the invariant of a pair** at an odd level, for the manifold without
a link in it: both are read off surgery diagrams, on which the two numbers agree. -/
theorem isSO3Value_iff_isPairValue :
    IsSO3Value r M o z ↔
      Odd r ∧ 3 ≤ r ∧ IsPairValue r (IsSO3Value.root r) M o (∅ : Skein.FramedLink I M) z := by
  rw [isPairValue_empty_iff_isSurgeryDiagram]
  constructor
  · rintro ⟨hr, h3, D, o', f, hD, rfl⟩
    obtain ⟨n, L, hL, -⟩ := id hD
    exact ⟨hr, h3, D, o', f, hD, diagramValue_eq_pairDiagramValue hr h3 hL⟩
  · rintro ⟨hr, h3, D, o', f, hD, rfl⟩
    obtain ⟨n, L, hL, -⟩ := id hD
    exact ⟨hr, h3, D, o', f, hD, (diagramValue_eq_pairDiagramValue hr h3 hL).symm⟩

end Checks.SO3Colours
