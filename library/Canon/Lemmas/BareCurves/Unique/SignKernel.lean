/-
A curve with a sign has no infinitesimal deformations.
-/
import Canon.Lemmas.BareCurves.Linear.NormalPlanes
import Canon.Lemmas.BareCurves.Linear.Sign
import Canon.Lemmas.BareCurves.Linear.TangentFields
import Canon.Lemmas.InstantonFloer.RelSignNegRow

/-!
# Curves with a sign have no infinitesimal deformations

The normal equation along a holomorphic curve with a sign has no solution but zero, for each complex
projection to a normal bundle.

## Main results

* `BareCurves.HasSignFor.eq_zero`
-/

open SkeinCount Set SingularInstanton Manifold
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {N : S → E →L[ℝ] E} {w : S → E}

/-- **The normal equation of a curve with a sign** has no solution but zero. -/
theorem HasSignFor.eq_zero {σ : ℤˣ} (h : HasSignFor J i closes u σ) (hu : IsBorderedCurve J i u)
    (hN : IsNormalProjection J u N) (hw : w ∈ bundleSections i u N)
    (h0 : ∀ p, (N p).comp (linearisedEquation J u w p) = 0) : w = 0 := by
  obtain ⟨-, I, -, c, hI, -, -, -, -, hT⟩ := h
  obtain ⟨-, -, -, -, hD⟩ := (hT.isFraming σ.ne_zero).1
  have hI0 (p : S) (e : E) : N p e = 0 ↔ I p e = 0 := by rw [hN.eq_zero_iff, (hI.2 p e).1]
  have hI3 (p : S) (e : E) : I p (I p (I p e)) = -I p e := (hI.2 p e).2.1
  let w' (p : S) : E := (-1 : ℝ) • I p (I p (w p))
  have hw' : IsSmoothAlong u w' := contMDiff_field_smul (-1) (hI.1 _ (hI.1 _ hw.1))
  have hd : IsSmoothAlong u (w' + (-1 : ℝ) • w) :=
    contMDiff_field_add hw' (contMDiff_field_smul _ hw.1)
  have h1 : w' ∈ normalSections u i I := by
    refine ⟨hw', fun p => by simp [w', hI3], fun p hp => ?_⟩
    obtain ⟨m, hm, v, hv⟩ := hw.2.2 p hp
    refine ⟨m, hm, v, ?_⟩
    have h2 : I p (w p) = I p (threefoldDeriv i m v) := by
      rw [← sub_eq_zero, ← map_sub, ← hI0, map_sub, hw.2.1, hv, sub_self]
    simp [w', h2]
  have h2 : normalOperator J u I 0 w' = 0 := by
    funext p
    ext v
    have h3 := linearisedEquation_mem_range hu.isAlmostComplexStructure hu.isHolomorphic
      hu.injective hd (fun q => (hI.2 q _).1.1 (by simp [w', hI3])) p v
    have h4 : w' = w + (w' + (-1 : ℝ) • w) := by module
    have h5 : I p (linearisedEquation J u w' p v) = 0 := by
      rw [h4, linearisedEquation_add hw.1 hd, add_apply, map_add, (hI.2 p _).1.2 h3, add_zero,
        ← hI0]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v) (h0 p)
    simp [normalOperator, h5]
  have h3 : (0 : S → E) ∈ normalSections u i I := by
    refine ⟨contMDiff_field_zero hu.contMDiff, fun p => by simp, fun p hp => ?_⟩
    obtain ⟨m, hm⟩ := hu.mapsTo hp
    exact ⟨m, hm, 0, by simp⟩
  have h4 : normalOperator J u I 0 0 = 0 := by
    funext p
    have h5 := linearisedEquation_smul (J := J) hw' 0 p
    rw [zero_smul, zero_smul] at h5
    simp [normalOperator, h5]
  have h5 : (0 : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈ normalForms J u I :=
    ⟨contMDiff_field_zero (hu.contMDiff.comp (Bundle.contMDiff_proj _)), fun p v => by simp,
      .of_forall fun p => rfl⟩
  have h6 := (hD 0 h5 Fin.elim0).unique (y₁ := (w', Fin.elim0)) (y₂ := (0, Fin.elim0))
    ⟨h1, Prod.ext (by simp [Border.extend, h2]) (Subsingleton.elim _ _)⟩
    ⟨h3, Prod.ext (by simp [Border.extend, h4]) (Subsingleton.elim _ _)⟩
  funext p
  have h7 : I p (I p (w p)) = 0 := by
    simpa [w'] using congrFun (congrArg Prod.fst h6) p
  rw [← hw.2.1 p, Pi.zero_apply, hI0, ← neg_eq_zero, ← hI3, h7, map_zero]

end BareCurves
