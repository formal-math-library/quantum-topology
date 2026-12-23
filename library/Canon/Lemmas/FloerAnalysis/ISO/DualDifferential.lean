/-
The hat differential of the two families in the other order is the transpose.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk

/-!
# Moduli spaces and differentials with the families interchanged

The half turn of the disk matches the moduli spaces of a path `J_s` for the pair `(a, b)` with
those of the path `J_{1 - s}` for `(b, a)`, ends exchanged.  So the count of disks from `y` to `x`
for `(b, a)` is that from `x` to `y` for `(a, b)`: the hat differentials are transposes.

## Main results

* `FloerAnalysis.Duality.reversePath`: the path `J_{1 - s}`.
* `FloerAnalysis.Duality.ncard_unparametrizedModuli_reverse`: the moduli spaces correspond.
* `FloerAnalysis.Duality.diskCount_reverse`: the counts of disks agree.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

namespace FloerAnalysis.Duality

section Moduli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The path `s ↦ J_{1 - s}`. -/
def reversePath (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p) :
    ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p :=
  fun s => J (1 - s)

/-- A path reversed twice is the path. -/
theorem reversePath_reversePath (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p) :
    reversePath I (reversePath I J) = J :=
  funext fun s => congrArg J (sub_sub_cancel 1 s)

variable [IsManifold I ∞ X] {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}

/-- The reversed path of a smooth path of almost complex structures is one. -/
theorem isAlmostComplexPath_reversePath (h : IsAlmostComplexPath I J) :
    IsAlmostComplexPath I (reversePath I J) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s hs => h.1 _ (hmem s hs), ?_⟩
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) (𝓘(ℝ, ℝ).prod I.tangent) ∞
      fun a : ℝ × TangentBundle I X => (1 - a.1, a.2) :=
    ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact h.2.comp hφ.contMDiffOn fun a ha => ⟨hmem _ ha.1, ha.2⟩

variable {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- A disk of a moduli space turns into one of the turned class and the reversed path. -/
theorem halfTurn_mem_moduliSpace {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace I J Tα Tβ x y φ) :
    halfTurn u ∈ moduliSpace I (reversePath I J) Tβ Tα y x (classEquiv φ) := by
  obtain ⟨hJ, hw, rfl, hh⟩ := hu
  exact ⟨isAlmostComplexPath_reversePath I hJ, isWhitneyDisk_halfTurn hw, rfl,
    isHolomorphicDisk_halfTurn (fun _ _ => rfl) hh⟩

/-- The unparametrised moduli space of the turned class is the turned moduli space. -/
theorem unparametrizedModuli_reverse :
    unparametrizedModuli I (reversePath I J) Tβ Tα y x (classEquiv φ) =
      (fun O => halfTurn '' O) '' unparametrizedModuli I J Tα Tβ x y φ := by
  ext O
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, ⟨halfTurn v, ?_, rfl⟩, ?_⟩
    · have := halfTurn_mem_moduliSpace I hv
      rwa [reversePath_reversePath, show classEquiv (classEquiv φ) = φ from
        classMap_classMap φ] at this
    · show halfTurn '' _ = _
      rw [image_setOf_isTranslate, halfTurn_halfTurn]
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨halfTurn u, halfTurn_mem_moduliSpace I hu, image_setOf_isTranslate u⟩

/-- The turned class has as many unparametrised disks for the reversed path. -/
theorem ncard_unparametrizedModuli_reverse :
    (unparametrizedModuli I (reversePath I J) Tβ Tα y x (classEquiv φ)).ncard =
      (unparametrizedModuli I J Tα Tβ x y φ).ncard := by
  have hinj : Function.Injective (halfTurn (X := X)) :=
    Function.LeftInverse.injective halfTurn_halfTurn
  rw [unparametrizedModuli_reverse, ncard_image_of_injective _ (image_injective.2 hinj)]

end Moduli

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X}

/-- The count of the disks from `y` to `x` for the reversed path and the families in the other
order is the count from `x` to `y`. -/
theorem diskCount_reverse
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    {J : ℝ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {x y : X}
    {P : WhitneyClass (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k))
      x y → Prop}
    {P' : WhitneyClass (torus.model q fun k => range (b k)) (torus.model q fun k => range (a k))
      y x → Prop}
    (hP : ∀ φ, P' (classEquiv φ) ↔ P φ) :
    diskCount q (fun k => range (b k)) (fun k => range (a k))
        (reversePath 𝓘(ℝ, Fin d → ℂ) J) y x P' =
      diskCount q (fun k => range (a k)) (fun k => range (b k)) J x y P := by
  classical
  unfold diskCount
  rw [← finsum_comp_equiv classEquiv]
  refine finsum_congr fun φ => if_congr ?_ ?_ rfl
  · rw [hasClassMaslovIndex_classEquiv_iff hfib ha hb hab, hP]
  · exact congrArg Nat.cast (ncard_unparametrizedModuli_reverse _)

end FloerAnalysis.Duality
