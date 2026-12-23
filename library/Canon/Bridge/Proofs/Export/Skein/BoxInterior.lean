/-
Insertions in a box moved to the interior, charted over the model vector space.
-/
import Canon.Export.Skein.BoxInsertion
import Canon.Bridge.Proofs.Skein.InverseInterior
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Skein.ThreadIsotopy
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Insertions in a box and the interior

The interior of a manifold, charted over the model vector space, is a manifold without boundary
that contains every box and every band.

## Main results

* `Export.interiorModelVal`: the inclusion of that manifold.
* `Export.exists_box_lift`, `Export.exists_band_lift`: boxes and bands lifted to it.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The interior of a manifold, charted over the model vector space. -/
abbrev InteriorModel : Type _ :=
  Manifold.OverVectorSpace I (Skein.OtherBridge.interiorPart I M)

variable {I M}

/-- The inclusion of the interior charted over the model vector space. -/
def interiorModelVal (z : InteriorModel I M) : M :=
  ((Manifold.OverVectorSpace.diffeomorph I (Skein.OtherBridge.interiorPart I M) ∞).symm z :
    Skein.OtherBridge.interiorPart I M)

/-- The orientation of the interior charted over the model vector space. -/
def interiorModelOrientation (o : Manifold.Orientation I M) :
    Manifold.Orientation 𝓘(ℝ, E) (InteriorModel I M) :=
  Manifold.OverVectorSpace.orientation (o.restrictOpens (Skein.OtherBridge.interiorPart I M))

variable (o : Manifold.Orientation I M)

/-- The inclusion is smooth. -/
theorem contMDiff_interiorModelVal :
    ContMDiff 𝓘(ℝ, E) I ∞ (interiorModelVal : InteriorModel I M → M) :=
  contMDiff_subtype_val.comp
    (Manifold.OverVectorSpace.diffeomorph I (Skein.OtherBridge.interiorPart I M) ∞).symm.contMDiff

/-- The inclusion is injective. -/
theorem injective_interiorModelVal : Injective (interiorModelVal : InteriorModel I M → M) :=
  Subtype.val_injective.comp
    (Manifold.OverVectorSpace.diffeomorph I (Skein.OtherBridge.interiorPart I M) ∞).symm.injective

/-- The inclusion preserves orientation. -/
theorem preserves_interiorModelVal :
    (interiorModelOrientation o).Preserves o (interiorModelVal : InteriorModel I M → M) := fun z =>
  (o.restrictOpens_preserves (Skein.OtherBridge.interiorPart I M) _).comp
    (Manifold.Orientation.Preserves.diffeomorph_symm
      (f := Manifold.OverVectorSpace.diffeomorph I (Skein.OtherBridge.interiorPart I M) ∞)
      (Manifold.OverVectorSpace.preserves_equiv
        (o.restrictOpens (Skein.OtherBridge.interiorPart I M))) z)
    (contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _)
    ((Manifold.OverVectorSpace.diffeomorph I (Skein.OtherBridge.interiorPart I M)
      ∞).symm.mdifferentiable (by simp) _)

/-- **A box lifts to the interior.** -/
theorem exists_box_lift {φ : EuclideanSpace ℝ (Fin 3) → M} (hsm : ContMDiff (𝓡 3) I ∞ φ)
    (hpr : (Manifold.Orientation.euclidean 3).Preserves o φ) (hinj : Injective φ) :
    ∃ φ' : EuclideanSpace ℝ (Fin 3) → InteriorModel I M, ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ φ' ∧
      (Manifold.Orientation.euclidean 3).Preserves (interiorModelOrientation o) φ' ∧
      Injective φ' ∧ ∀ q, interiorModelVal (φ' q) = φ q := by
  let e := Manifold.OverVectorSpace.diffeomorph I (Skein.OtherBridge.interiorPart I M) ∞
  let φ₁ : EuclideanSpace ℝ (Fin 3) → Skein.OtherBridge.interiorPart I M := fun q =>
    ⟨φ q, Skein.isInteriorPoint_of_preserves hsm hpr BoundarylessManifold.isInteriorPoint⟩
  have h₁ : ContMDiff (𝓡 3) I ∞ φ₁ :=
    (ContMDiff.subtypeVal_comp_iff (Skein.OtherBridge.interiorPart I M) φ₁).1 hsm
  have h₂ : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ fun q => e (φ₁ q) := e.contMDiff.comp h₁
  have hval : ∀ q, interiorModelVal (e (φ₁ q)) = φ q := fun q => by
    simp only [interiorModelVal]
    exact congrArg Subtype.val (e.symm_apply_apply (φ₁ q))
  refine ⟨fun q => e (φ₁ q), h₂, fun q => ?_, fun a b h => hinj ?_, hval⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left (f := fun q => e (φ₁ q))
      (preserves_interiorModelVal o _) ?_ (contMDiff_interiorModelVal.mdifferentiable (by simp) _)
      (h₂.mdifferentiable (by simp) q)
    rw [show interiorModelVal ∘ (fun q => e (φ₁ q)) = φ from funext hval]
    exact hpr q
  · rw [← hval a, ← hval b]
    exact congrArg interiorModelVal h

/-- **A family of bands lifts to the interior**, with its values on the strips, and is flat in a
lifted box where the family is flat in the box. -/
theorem exists_band_lift [T2Space M] {k : ℕ} {b : Fin k → ℝ × ℝ → M}
    (hb : Skein.IsBandFamily I b) :
    ∃ b' : Fin k → ℝ × ℝ → InteriorModel I M, Skein.IsBandFamily 𝓘(ℝ, E) b' ∧
      (∀ i s t, |t| ≤ 1 → interiorModelVal (b' i (s, t)) = b i (s, t)) ∧
      centreLines b' = interiorModelVal ⁻¹' centreLines b ∧
      Skein.bandSet b' = interiorModelVal ⁻¹' Skein.bandSet b := by
  let e := Manifold.OverVectorSpace.diffeomorph I (Skein.OtherBridge.interiorPart I M) ∞
  obtain ⟨b₁, hb₁, hval⟩ := hb.exists_opens (U := Skein.OtherBridge.interiorPart I M) hb.2.2.2.2
  have hb₂ : Skein.IsBandFamily 𝓘(ℝ, E) fun i p => e (b₁ i p) :=
    hb₁.comp_of_injOn e.contMDiff e.injective.injOn
      (fun z _ => (e.mfderivToContinuousLinearEquiv (by simp) z).injective)
      fun z _ => BoundarylessManifold.isInteriorPoint
  have hv : ∀ i s t, |t| ≤ 1 → interiorModelVal (e (b₁ i (s, t))) = b i (s, t) := fun i s t ht => by
    simp only [interiorModelVal]
    exact (congrArg Subtype.val (e.symm_apply_apply (b₁ i (s, t)))).trans (hval i s t ht)
  refine ⟨_, hb₂, hv, ?_, ?_⟩
  · ext z
    simp only [centreLines, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨i, s, rfl⟩
      exact ⟨i, s, (hv i s 0 (by simp)).symm⟩
    · rintro ⟨i, s, h⟩
      exact ⟨i, s, injective_interiorModelVal ((hv i s 0 (by simp)).trans h)⟩
  · ext z
    simp only [Skein.bandSet, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (hv i s t ht).symm⟩
    · rintro ⟨i, s, t, ht, h⟩
      exact ⟨i, s, t, ht, injective_interiorModelVal ((hv i s t ht).trans h)⟩

/-- Lifted bands are flat in the lifted box where the bands are flat in the box. -/
theorem IsFlatInBox.of_interiorModelVal {k : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {b : Fin k → ℝ × ℝ → M} (hflat : IsFlatInBox φ b)
    {φ' : EuclideanSpace ℝ (Fin 3) → InteriorModel I M} (hφ' : ∀ q, interiorModelVal (φ' q) = φ q)
    {b' : Fin k → ℝ × ℝ → InteriorModel I M}
    (hb' : ∀ i s t, |t| ≤ 1 → interiorModelVal (b' i (s, t)) = b i (s, t)) :
    IsFlatInBox φ' b' := by
  rintro i s t ht ⟨q, hq⟩
  obtain ⟨g, hg, hdet⟩ := hflat i s t ht ⟨q, by rw [← hφ', hq, hb' i s t ht.le]⟩
  refine ⟨g, ?_, hdet⟩
  filter_upwards [hg, (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
    (show |((s, t) : ℝ × ℝ).2| < 1 from ht)] with p hp hp1
  exact injective_interiorModelVal (by rw [hb' i p.1 p.2 (le_of_lt hp1), hp, hφ'])

end Export

end
