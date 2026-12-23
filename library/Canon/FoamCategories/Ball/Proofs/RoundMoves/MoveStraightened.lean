/-
The isotopy of a straightening and a disc far off a link.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.StraightenedExists
import Canon.Lemmas.FoamCategories.Lasagna.DrawnCurves

/-!
# Straightenings and far discs

A homeomorphism of the plane that straightens stubs fixes a body, so it ends an isotopy of the
plane, as shrinking the picture towards a fixed point inside the body shows, and every link is
off some round disc apart from a given one.

## Main results

* `FloerLinks.RoundMoves.exists_planeIsotopy_of_eqOn_interior`: the isotopy.
* `FloerLinks.RoundMoves.exists_farDisc`: the disc off the link.
-/

open Set Filter Topology GlFoam FoamCat
open FloerLinks.MorseFlat FloerLinks.Adapted
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.RoundMoves

/-- A homeomorphism of the plane that fixes a set with interior points is the end of an isotopy of
the plane. -/
theorem exists_planeIsotopy_of_eqOn_interior {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {Q : Set (ℝ × ℝ)}
    (hk : EqOn k id Q) (hne : (interior Q).Nonempty) :
    ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = k x := by
  classical
  obtain ⟨p, hp⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  let S (t : ℝ) (ht : DrawnCurves.clampUnit t ≠ 0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    ((Homeomorph.addRight (-p)).trans (Homeomorph.smulOfNeZero _ ht)).trans (Homeomorph.addLeft p)
  let Ψ : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun t =>
    if ht : DrawnCurves.clampUnit t = 0 then Homeomorph.refl _
    else ((S t ht).trans k).trans (S t ht).symm
  have hΨ : ∀ t x, DrawnCurves.clampUnit t ≠ 0 → Ψ t x = p + (DrawnCurves.clampUnit t)⁻¹ •
      (k (p + DrawnCurves.clampUnit t • (x - p)) - p) := fun t x ht => by
    simp only [Ψ, dif_neg ht, Homeomorph.trans_apply]
    rw [(S t ht).symm_apply_eq]
    simp [S, smul_inv_smul₀ ht, ← sub_eq_add_neg]
  have hnear : ∀ t x, ‖DrawnCurves.clampUnit t • (x - p)‖ < δ → Ψ t x = x := fun t x h => by
    by_cases ht : DrawnCurves.clampUnit t = 0
    · simp [Ψ, dif_pos ht]
    · rw [hΨ t x ht,
        hk (interior_subset (hball (by simpa [Metric.mem_ball, dist_eq_norm] using h)))]
      simp [inv_smul_smul₀ ht]
  have hcl : Continuous fun y : ℝ × (ℝ × ℝ) => DrawnCurves.clampUnit y.1 :=
    DrawnCurves.continuous_clampUnit.comp continuous_fst
  have hc : Continuous fun y : ℝ × (ℝ × ℝ) => Ψ y.1 y.2 := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : DrawnCurves.clampUnit y.1 = 0
    · have hev : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 y, ‖DrawnCurves.clampUnit z.1 • (z.2 - p)‖ < δ := by
        refine ((hcl.smul (continuous_snd.sub continuous_const)).norm).continuousAt.eventually_lt
          continuousAt_const ?_
        simpa [hy] using hδ
      exact continuousAt_snd.congr (hev.mono fun z hz => (hnear z.1 z.2 hz).symm)
    · have hev : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 y, DrawnCurves.clampUnit z.1 ≠ 0 :=
        hcl.continuousAt.eventually_ne hy
      refine ContinuousAt.congr ?_ (hev.mono fun z hz => (hΨ z.1 z.2 hz).symm)
      exact continuousAt_const.add ((hcl.continuousAt.inv₀ hy).smul
        (((k.continuous.continuousAt).comp (continuousAt_const.add
          (hcl.continuousAt.smul (continuousAt_snd.sub continuousAt_const)))).sub
            continuousAt_const))
  refine ⟨⟨Ψ, hc, fun x => ?_⟩, fun x => ?_⟩
  · simp [Ψ, DrawnCurves.clampUnit_zero]
  · show Ψ 1 x = k x
    rw [hΨ 1 x (by simp [DrawnCurves.clampUnit_one]), DrawnCurves.clampUnit_one]
    simp

/-- A link misses the rim of some round disc apart from a given one. -/
theorem exists_farDisc {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (c : ℝ × ℝ)
    (r : ℝ) : ∃ c' r', Adapted.CrossesRim L c' r' ∧
      Disjoint (roundDisc c r) (roundDisc c' r') := by
  have hK : IsCompact (roundDisc c r ∪ ⋃ i, range fun θ => planeProj (L i θ)) := by
    refine (isCompact_roundDisc c r).union (isCompact_iUnion fun i => ?_)
    refine Function.Periodic.compact_of_continuous
      (fun θ => congrArg planeProj (L.periodic i θ)) (by positivity : (2 * Real.pi : ℝ) ≠ 0) ?_
    have hcont := (L.contDiff i).continuous
    unfold planeProj
    fun_prop
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).bddAbove
  have hfar : ∀ z ∈ roundDisc ((R + 2, 0) : ℝ × ℝ) 1,
      z ∉ roundDisc c r ∪ ⋃ i, range fun θ => planeProj (L i θ) := fun z hz hzK => by
    have h := hR (mem_image_of_mem _ hzK)
    have hz' : (z.1 - (R + 2)) ^ 2 + (z.2 - 0) ^ 2 ≤ 1 ^ 2 := hz
    nlinarith [sq_nonneg (z.2 - 0)]
  have hoff : ∀ i θ, planeProj (L i θ) ∉ roundDisc ((R + 2, 0) : ℝ × ℝ) 1 :=
    fun i θ h => hfar _ h (.inr (mem_iUnion.2 ⟨i, θ, rfl⟩))
  refine ⟨(R + 2, 0), 1, ⟨one_pos, fun i θ h => absurd ?_ (hoff i θ),
    fun i j s t _ h => absurd ?_ (hoff i s)⟩,
    disjoint_left.2 fun z hz hz' => hfar z hz' (.inl hz)⟩
  · show (L i θ 0 - (R + 2)) ^ 2 + (L i θ 1 - 0) ^ 2 ≤ 1 ^ 2
    exact h.le
  · exact (isCompact_roundDisc _ _).isClosed.frontier_subset h

end FloerLinks.RoundMoves

end
