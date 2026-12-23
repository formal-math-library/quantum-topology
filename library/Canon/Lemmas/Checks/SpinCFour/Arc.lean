/-
Finitely many points of a four-manifold on one arc.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Points on an arc

Let the arc `γ` of a four-manifold have its inner points in a connected open set `W` of interior
points.  Finitely many points of `W` are moved onto `γ` by a diffeomorphism that fixes the points
outside `W`.  So they lie on a compact one-manifold whose complement is that of `γ`.

## Main results

* `Checks.SpinCFour.exists_isEmbeddedOneManifold_preimage`: the one-manifold.
-/

open Set Function Module FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SpinCFour

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {γ : Icc (0 : ℝ) 1 → X}

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- An arc without double points whose velocity is not zero is a compact one-manifold. -/
theorem isEmbeddedOneManifold_range (hγ : ContMDiff (𝓡∂ 1) (𝓡∂ 4) ∞ γ) (hinj : Injective γ)
    (hvel : ∀ t, mfderiv (𝓡∂ 1) (𝓡∂ 4) γ t 1 ≠ 0)
    (hint : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → (𝓡∂ 4).IsInteriorPoint (γ t)) :
    IsEmbeddedOneManifold (range γ) := by
  let a : ℝ → X := γ ∘ projIcc 0 1 zero_le_one
  have ha : ∀ t : Icc (0 : ℝ) 1, a t = γ t := fun t => congrArg γ (projIcc_val zero_le_one t)
  refine ⟨1, 0, fun _ => a, Fin.elim0, fun _ => ⟨contMDiffOn_comp_projIcc_iff.2 hγ, fun s hs => ?_⟩,
    fun i => i.elim0, fun _ s hs => ?_, fun i => i.elim0, ?_, ?_⟩
  · have h : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) a (Icc 0 1) s (1 : ℝ) ≠ 0 := fun h =>
      hvel ⟨s, hs⟩ ((mfderivWithin_comp_projIcc_one (f := γ) (w := ⟨s, hs⟩)).symm.trans h)
    refine (injective_iff_map_eq_zero _).2 fun (u : ℝ) hu => ?_
    have e : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) a (Icc 0 1) s (u • (1 : ℝ)) =
        u • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) a (Icc 0 1) s (1 : ℝ) := map_smul _ _ _
    rw [smul_eq_mul, mul_one] at e
    exact (smul_eq_zero.1 (e.symm.trans hu)).resolve_right h
  · have h := hint ⟨s, hs.1.le, hs.2.le⟩ hs
    rwa [← ha] at h
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact continuous_sum_dom.2 ⟨(hγ.continuous.comp continuous_snd).congr fun p => (ha p.2).symm,
        continuous_of_const fun p => p.1.elim0⟩
    · rintro (⟨i, s⟩ | ⟨i, -⟩) (⟨j, t⟩ | ⟨j, -⟩) h
      · exact congrArg Sum.inl (Prod.ext (Subsingleton.elim i j)
          (hinj ((ha s).symm.trans (Eq.trans h (ha t)))))
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨Sum.inl (0, t), ha t⟩
    · rintro _ ⟨⟨i, t⟩ | ⟨i, -⟩, rfl⟩
      · exact ⟨t, (ha t).symm⟩
      · exact i.elim0

omit [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- The velocity of an arc that a map takes to a segment is not zero. -/
theorem mfderiv_ne_zero_of_segment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} {t : Icc (0 : ℝ) 1} (hf : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, F) f (γ t))
    (hγ : ContMDiff (𝓡∂ 1) (𝓡∂ 4) ∞ γ) {v w : F} (hv : v ≠ 0)
    (h : ∀ t, f (γ t) = (t : ℝ) • v + w) : mfderiv (𝓡∂ 1) (𝓡∂ 4) γ t 1 ≠ 0 := by
  intro ht
  have h1 := mfderiv_comp t hf (hγ.mdifferentiableAt (by simp))
  have h2 : HasFDerivAt (fun s : ℝ => s • v + w) ((ContinuousLinearMap.id ℝ ℝ).smulRight v) t :=
    ((hasFDerivAt_id (t : ℝ)).smul_const v).add_const w
  have h3 := mfderiv_comp t h2.differentiableAt.mdifferentiableAt
    (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := ∞) (by simp))
  rw [show f ∘ γ = (fun s : ℝ => s • v + w) ∘ Subtype.val from funext h, h3,
    mfderiv_eq_fderiv, h2.fderiv] at h1
  have h4 : (ContinuousLinearMap.id ℝ ℝ).smulRight v (mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val t 1) =
      mfderiv (𝓡∂ 4) 𝓘(ℝ, F) f (γ t) (mfderiv (𝓡∂ 1) (𝓡∂ 4) γ t 1) := congrArg (fun L => L 1) h1
  rw [mfderiv_subtypeVal_Icc_one, ht, map_zero] at h4
  exact hv ((one_smul ℝ v).symm.trans h4)

omit [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- An arc that a smooth map takes to a segment has no double points, and its velocity is not
zero. -/
theorem injective_and_mfderiv_ne_zero_of_segment {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : X → F} (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, F) ∞ f)
    (hγ : ContMDiff (𝓡∂ 1) (𝓡∂ 4) ∞ γ) {v w : F} (hv : v ≠ 0)
    (h : ∀ t, f (γ t) = (t : ℝ) • v + w) :
    Injective γ ∧ ∀ t, mfderiv (𝓡∂ 1) (𝓡∂ 4) γ t 1 ≠ 0 :=
  ⟨fun s t hst => Subtype.ext (smul_left_injective ℝ hv
    (add_right_cancel ((h s).symm.trans ((congrArg f hst).trans (h t))))),
    fun _ => mfderiv_ne_zero_of_segment (hf.mdifferentiableAt (by simp)) hγ hv h⟩

/-- **Finitely many points lie on a one-manifold with the complement of the arc.** -/
theorem exists_isEmbeddedOneManifold_preimage (hγ : ContMDiff (𝓡∂ 1) (𝓡∂ 4) ∞ γ)
    (hinj : Injective γ) (hvel : ∀ t, mfderiv (𝓡∂ 1) (𝓡∂ 4) γ t 1 ≠ 0) {W : Set X}
    (hWo : IsOpen W) (hW : IsPreconnected W) (hWi : ∀ x ∈ W, (𝓡∂ 4).IsInteriorPoint x)
    (hγW : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → γ t ∈ W) (P : Finset X)
    (hP : ∀ p ∈ P, p ∈ W) :
    ∃ φ : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X, IsEmbeddedOneManifold (φ ⁻¹' range γ) ∧
      (P : Set X) ⊆ φ ⁻¹' range γ ∧ ∀ x ∉ W, φ x = x := by
  have hn : ∀ p : P, (((P.equivFin p : ℕ) : ℝ) + 1) / (P.card + 1) ∈ Ioo (0 : ℝ) 1 := fun p => by
    have h : (((P.equivFin p : ℕ) : ℝ)) + 1 ≤ P.card := by exact_mod_cast (P.equivFin p).2
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  let y : P → X := fun p => γ ⟨_, Ioo_subset_Icc_self (hn p)⟩
  have hy : Injective y := fun p q h => by
    have h1 := congrArg Subtype.val (hinj h)
    have h2 : (0 : ℝ) < P.card + 1 := by positivity
    exact P.equivFin.injective (Fin.ext (by
      exact_mod_cast add_right_cancel ((div_left_inj' h2.ne').1 h1)))
  obtain ⟨φ, hφ, hφW, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡∂ 4) (by simp) hWo hW hWi (x := fun p : P => (p : X)) (y := y)
    Subtype.val_injective hy (fun p => hP p p.2) fun p => hγW _ (hn p)
  have hr : φ ⁻¹' range γ = range (φ.symm ∘ γ) := by
    rw [range_comp]
    exact (φ.toEquiv.image_symm_eq_preimage _).symm
  refine ⟨φ, hr ▸ isEmbeddedOneManifold_range (φ.symm.contMDiff.comp hγ)
    (φ.symm.injective.comp hinj) (fun t h => hvel t ?_) fun t ht => ?_,
    fun p hp => ⟨_, (hφ ⟨p, hp⟩).symm⟩, hφW⟩
  · have e : φ ∘ φ.symm ∘ γ = γ := funext fun t => φ.apply_symm_apply _
    have h1 := mfderiv_comp t (φ.contMDiff.mdifferentiableAt (by simp))
      ((φ.symm.contMDiff.comp hγ).mdifferentiableAt (by simp) (x := t))
    rw [e] at h1
    rw [h1]
    exact (congrArg (mfderiv (𝓡∂ 4) (𝓡∂ 4) φ (φ.symm (γ t))) h).trans (map_zero _)
  · exact ((φ.symm.isLocalDiffeomorph (γ t)).isInteriorPoint_iff (by simp)).1 (hWi _ (hγW t ht))

end Checks.SpinCFour
