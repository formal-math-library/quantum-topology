/-
Isotopic diagrams with numbered pairs have equivalent minus complexes, given short steps.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.ISO.FourMoves
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Dual
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Steps
import Canon.Lemmas.FloerAnalysis.LINK.Transport

/-!
# The minus complex of numbered diagrams along an isotopy

An isotopy which keeps the numbers of the pairs is traced through four witnessed moves of one
family each, and each of these through short steps, as for doubly pointed diagrams.  All the
diagrams met on the way have the numbered pairs of the last one and are admissible by their
witnesses.  So a class of diagrams that is kept by isotopies to admissible diagrams contains them,
and the equivalences up to shifts of the steps compose.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.withDiagramFamilies`: other circles with the same numbered pairs.
* `FloerAnalysis.Link.LinkPointed.IsotopyInputs`: what is needed of a class and of single steps.

## Main results

* `FloerAnalysis.Link.LinkPointed.areEquivalentForGoodPaths_of_witnessedMove`: a witnessed move.
* `FloerAnalysis.Link.LinkPointed.areEquivalentForGoodPaths_of_isIsotopic`: isotopic diagrams.
-/

open Set HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open Isotopy

variable {k r : ℕ}

/-- The diagram on the surface of `P` of two crossing families, with the pairs of `P`. -/
abbrev withDiagramFamilies (P : LinkPointed k) {a c : Fin P.D.d → Circle → P.D.Surface}
    (ha : IsDiagramFamily P.D a) (hc : IsDiagramFamily P.D c) (hx : CurveFamily.Crosses a c) :
    LinkPointed k :=
  ⟨withCircles ha hc hx, P.w, P.z, P.w_injective, P.range_w⟩

variable (comp : Fin k → Fin r)

/-- What the invariance under isotopies takes from other results on a class of numbered
diagrams: it has valid diagrams with good paths and equivalent complexes for any two of them, is
kept by isotopies to admissible diagrams and by the interchange of the families, and a short step
between diagrams of the class keeps the complexes. -/
structure IsotopyInputs (V : LinkPointed k → Prop) : Prop where
  /-- The diagrams are valid. -/
  valid : ∀ P, V P → P.IsValid comp
  /-- Isotopies to admissible diagrams keep the class. -/
  isotopy : ∀ P Q, V P → P.IsIsotopic Q → Q.D.IsAdmissible → V Q
  /-- The families interchanged. -/
  dual : ∀ P, V P → V P.dual
  /-- Good paths exist. -/
  good : ∀ P, V P → ∃ A J, IsGood P A J
  /-- The complexes of good paths of one diagram are equivalent. -/
  refl : ∀ P, V P → AreEquivalentForGoodPaths comp IsGood P P
  /-- One short step. -/
  step : ∀ (P : LinkPointed k) (Q : Set P.D.Surface) (c c' : Fin P.D.d → Circle → P.D.Surface)
    (hc : IsDiagramFamily P.D c) (hc' : IsDiagramFamily P.D c')
    (hx : CurveFamily.Crosses P.D.lower c) (hx' : CurveFamily.Crosses P.D.lower c')
    (G : Fin P.D.d → ℝ × ℝ → P.D.Surface),
    Q.Finite → IsCircleWitness (range P.D.w) Q P.D.lower c →
    IsBandFamily (range P.D.w ∪ range P.z ∪ Q) G →
    (∀ i, range (c i) = range fun t => G i (t, 0)) →
    (∀ i, range (c' i) = range fun t => G i (t, 1 / 4 * Real.sin t)) →
    (∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet P.D.lower) →
    (∀ i, P.z i ∉ circleSet P.D.lower) →
    V (P.withDiagramFamilies (isDiagramFamily_lower P.D) hc hx) →
    V (P.withDiagramFamilies (isDiagramFamily_lower P.D) hc' hx') →
    AreEquivalentForGoodPaths comp IsGood (P.withDiagramFamilies (isDiagramFamily_lower P.D) hc hx)
      (P.withDiagramFamilies (isDiagramFamily_lower P.D) hc' hx')

variable {comp} {V : LinkPointed k → Prop}

/-- Circles with the same images are isotopic to each other, standing still. -/
private theorem isotopy_of_range_eq {D : PointedDiagram} {K : Set D.Surface}
    {c c' : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c)
    (hK : Disjoint K (circleSet c)) (hr : range (range ∘ c') = range (range ∘ c)) :
    IsSmoothCircleIsotopy K c c' :=
  ⟨fun i p => c i p.2, fun i => (hc.isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl,
    hr.symm, fun _ _ => ⟨fun i => ⟨hc.isSmoothEmbedding i,
      (hK.mono_right (subset_iUnion (fun j => range (c j)) i)).symm⟩, hc.disjoint⟩⟩

/-- **A witnessed move of the upper circles keeps the minus complex.** -/
theorem areEquivalentForGoodPaths_of_witnessedMove (I : IsotopyInputs comp V) (P : LinkPointed k)
    {a c c' : Fin P.D.d → Circle → P.D.Surface} (ha : IsDiagramFamily P.D a)
    (hc : IsDiagramFamily P.D c) (hc' : IsDiagramFamily P.D c') (hx : CurveFamily.Crosses a c)
    (hx' : CurveFamily.Crosses a c') (hz : ∀ i, P.z i ∉ circleSet a)
    (h : IsWitnessedMove P.D (range P.z) a c c') (hV : V (P.withDiagramFamilies ha hc hx)) :
    V (P.withDiagramFamilies ha hc' hx') ∧ AreEquivalentForGoodPaths comp IsGood
      (P.withDiagramFamilies ha hc hx) (P.withDiagramFamilies ha hc' hx') := by
  classical
  set P₀ := P.withDiagramFamilies ha hc hx with hP₀
  set z : Finset P₀.D.Surface := Finset.univ.image P.z with hzdef
  have hzs : (z : Set P₀.D.Surface) = range P.z := by
    rw [hzdef, Finset.coe_image, Finset.coe_univ, image_univ]
  have hfam : ∀ {x : Fin P.D.d → Circle → P.D.Surface}, IsDiagramFamily P₀.D x ↔
      IsDiagramFamily P.D x :=
    fun {x} => ⟨fun h => ⟨h.isSmoothEmbedding, h.disjoint, h.w_notMem, h.component⟩,
      fun h => ⟨h.isSmoothEmbedding, h.disjoint, h.w_notMem, h.component⟩⟩
  have hKa : Disjoint (range P.D.w ∪ range P.z) (circleSet a) :=
    disjoint_union_left.2 ⟨disjoint_left.2 fun _ ⟨m, hm⟩ h => ha.w_notMem m (hm ▸ h),
      disjoint_left.2 fun _ ⟨i, hi⟩ h => hz i (hi ▸ h)⟩
  have hl : IsSmoothCircleIsotopy (range P.D.w ∪ range P.z) a a := isotopy_of_range_eq ha hKa rfl
  -- the diagrams on the way lie in the class
  have move : ∀ {c₀ c₁ : Fin P.D.d → Circle → P.D.Surface} (h₀ : IsDiagramFamily P.D c₀)
      (x₀ : CurveFamily.Crosses a c₀) (h₁ : IsDiagramFamily P.D c₁)
      (x₁ : CurveFamily.Crosses a c₁) {Q : Set P.D.Surface}, Q.Finite →
      IsCircleWitness (range P.D.w) Q a c₀ →
      IsSmoothCircleIsotopy (range P.D.w ∪ range P.z ∪ Q) c₀ c₁ →
      V (P.withDiagramFamilies ha h₀ x₀) → V (P.withDiagramFamilies ha h₁ x₁) := by
    intro c₀ c₁ h₀ x₀ h₁ x₁ Q hQ hw hiso hV₀
    refine I.isotopy _ _ hV₀ ⟨Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞, fun i => ⟨rfl, rfl⟩,
      hl, isSmoothCircleIsotopy_mono hiso subset_union_left⟩ ?_
    exact isAdmissible_withCircles ha h₁ x₁ (hw.move
      (((finite_range P.D.w).union (finite_range P.z)).union hQ).isClosed
      (union_subset (subset_union_left.trans subset_union_left) subset_union_right) hiso)
  refine rel_of_witnessedMove (D := P₀.D) (z := z) (T := fun c₀ c₁ =>
      ∀ (h₀ : IsDiagramFamily P.D c₀) (x₀ : CurveFamily.Crosses a c₀)
        (h₁ : IsDiagramFamily P.D c₁) (x₁ : CurveFamily.Crosses a c₁),
        V (P.withDiagramFamilies ha h₀ x₀) → V (P.withDiagramFamilies ha h₁ x₁) ∧
          AreEquivalentForGoodPaths comp IsGood (P.withDiagramFamilies ha h₀ x₀)
            (P.withDiagramFamilies ha h₁ x₁))
    (fun c₀ c₁ _ _ _ _ hw hz₀ hr h₀ x₀ h₁ x₁ hV₀ => ?_)
    (fun c₀ c₁ c₂ hm xm h₀₁ h₁₂ h₀ x₀ h₂ x₂ hV₀ => ?_)
    (fun Q c₀ c₁ G _ _ _ _ hQ hw hG e₀ e₁ hoff h₀ x₀ h₁ x₁ hV₀ => ?_)
    (hfam.2 hc) (hfam.2 hc') hx hx' (by rw [hzs]; exact h) hc hx hc' hx' hV
  · obtain ⟨Q, hQ, hw⟩ := hw
    have hK : Disjoint (range P.D.w ∪ range P.z ∪ Q) (circleSet c₀) :=
      disjoint_union_left.2 ⟨disjoint_union_left.2
        ⟨disjoint_left.2 fun _ ⟨m, hm⟩ h => h₀.w_notMem m (hm ▸ h),
          disjoint_left.2 fun p hp => hz₀ p (Finset.mem_coe.1 (hzs ▸ hp))⟩,
        (disjoint_union_left.1 hw.1).2.mono_right subset_union_right⟩
    have hV₁ := move h₀ x₀ h₁ x₁ hQ hw (isotopy_of_range_eq h₀ hK hr) hV₀
    exact ⟨hV₁, areEquivalentForGoodPaths_of_biholomorphism (I.refl _ hV₀) (I.refl _ hV₁)
      (Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞) rfl hr.symm (fun _ => rfl) (fun _ => rfl)
      (I.valid _ hV₁)⟩
  · obtain ⟨hV₁, e₀₁⟩ := h₀₁ h₀ x₀ (hfam.1 hm) xm hV₀
    obtain ⟨hV₂, e₁₂⟩ := h₁₂ (hfam.1 hm) xm h₂ x₂ hV₁
    exact ⟨hV₂, e₀₁.trans e₁₂ (I.good _ hV₁) (I.valid _ hV₁)⟩
  · rw [hzs] at hG
    obtain ⟨F, hF, hF0, hF1, ht⟩ := hG.isSmoothCircleIsotopy_bandCurve (v := 0)
      (v' := (1 / 4, 0)) (by simp) (by norm_num)
    have hiso : IsSmoothCircleIsotopy (range P.D.w ∪ range P.z ∪ Q) c₀ c₁ := by
      refine ⟨F, hF, hF0.trans ?_, hF1.trans ?_, ht⟩
      · exact congrArg range (funext fun i => (hG.range_bandCurve_zero i).trans (e₀ i).symm)
      · exact congrArg range (funext fun i => by
          show range (bandCurve G (1 / 4, 0) i) = range (c₁ i)
          rw [hG.range_bandCurve, e₁]
          simp [wave])
    have hV₁ := move h₀ x₀ h₁ x₁ hQ hw hiso hV₀
    exact ⟨hV₁, I.step P₀ Q c₀ c₁ (hfam.2 h₀) (hfam.2 h₁) x₀ x₁ G hQ hw hG e₀ e₁ hoff hz hV₀
      hV₁⟩

/-- A witnessed move of the lower circles keeps the minus complex. -/
theorem areEquivalentForGoodPaths_of_witnessedMove_lower (I : IsotopyInputs comp V)
    (P : LinkPointed k) {a c c' : Fin P.D.d → Circle → P.D.Surface}
    (ha : IsDiagramFamily P.D a) (hc : IsDiagramFamily P.D c) (hc' : IsDiagramFamily P.D c')
    (hx : CurveFamily.Crosses c a) (hx' : CurveFamily.Crosses c' a)
    (hz : ∀ i, P.z i ∉ circleSet a) (h : IsWitnessedMove P.D (range P.z) a c c')
    (hV : V (P.withDiagramFamilies hc ha hx)) :
    V (P.withDiagramFamilies hc' ha hx') ∧ AreEquivalentForGoodPaths comp IsGood
      (P.withDiagramFamilies hc ha hx) (P.withDiagramFamilies hc' ha hx') := by
  obtain ⟨h₁, h₂⟩ := areEquivalentForGoodPaths_of_witnessedMove I P ha hc hc' (crosses_swap hx)
    (crosses_swap hx') hz h (I.dual _ hV)
  exact ⟨I.dual _ h₁, AreEquivalentForGoodPaths.of_dual h₂⟩

/-- **Isotopic diagrams of the class have equivalent minus complexes**, for all data and good
paths. -/
theorem areEquivalentForGoodPaths_of_isIsotopic (I : IsotopyInputs comp V)
    {P Q : LinkPointed k} (hP : V P) (h : P.IsIsotopic Q) (hQ : Q.D.IsAdmissible) :
    V Q ∧ AreEquivalentForGoodPaths comp IsGood P Q := by
  have hVQ := I.isotopy P Q hP h hQ
  refine ⟨hVQ, ?_⟩
  obtain ⟨e, hm, Hl, Hu⟩ := h
  have hdd : P.D.d = Q.D.d := card_eq_of_isSmoothCircleIsotopy Hl Q.D.lower_disjoint
  -- the circles of `P` carried to the surface of `Q`
  set a : Fin Q.D.d → Circle → Q.D.Surface := fun i => e ∘ P.D.lower (Fin.cast hdd.symm i)
    with ha_def
  set c : Fin Q.D.d → Circle → Q.D.Surface := fun i => e ∘ P.D.upper (Fin.cast hdd.symm i)
    with hc_def
  have hal : range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ a) :=
    ((finCongr hdd.symm).surjective.range_comp fun i => range (e ∘ P.D.lower i)).symm
  have hcu : range (fun i => range (e ∘ P.D.upper i)) = range (range ∘ c) :=
    ((finCongr hdd.symm).surjective.range_comp fun i => range (e ∘ P.D.upper i)).symm
  have hA : IsClosed (range Q.D.w ∪ range Q.z) :=
    ((finite_range Q.D.w).union (finite_range Q.z)).isClosed
  have Hla : IsSmoothCircleIsotopy (range Q.D.w ∪ range Q.z) Q.D.lower a :=
    isSmoothCircleIsotopy_symm_cast Hl hdd
  have Huc : IsSmoothCircleIsotopy (range Q.D.w ∪ range Q.z) Q.D.upper c :=
    isSmoothCircleIsotopy_symm_cast Hu hdd
  have hdis : ∀ {γ : Fin P.D.d → Circle → P.D.Surface},
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) →
      Pairwise fun i j => Disjoint (range (e ∘ γ (Fin.cast hdd.symm i)))
        (range (e ∘ γ (Fin.cast hdd.symm j))) := fun {γ} hγ i j hij => by
    simp only [range_comp]
    exact disjoint_image_of_injective e.injective
      (hγ fun he => hij (Fin.cast_injective _ he))
  have hfa : IsDiagramFamily Q.D a := (isDiagramFamily_lower Q.D).move hA subset_union_left Hla
    (fun i => (P.D.lower_isSmoothEmbedding _).diffeomorph_comp (Transport.realMap e))
    (hdis P.D.lower_disjoint)
  have hfc : IsDiagramFamily Q.D c := (isDiagramFamily_upper Q.D).move hA subset_union_left Huc
    (fun i => (P.D.upper_isSmoothEmbedding _).diffeomorph_comp (Transport.realMap e))
    (hdis P.D.upper_disjoint)
  have hx : CurveFamily.Crosses a c := fun i j =>
    MOV.crosses_comp (Transport.realMap e) (fun i => (P.D.lower_isSmoothEmbedding i).contMDiff)
      (fun j => (P.D.upper_isSmoothEmbedding j).contMDiff) P.D.transverse _ _
  have hadm : (withCircles hfa hfc hx).IsAdmissible :=
    Transport.isAdmissible_map (D' := withCircles hfa hfc hx) (σ := e) hal hcu
      hm.image_range_w (I.valid P hP).isAdmissible
  -- four witnessed moves from `Q` to the carried circles
  have hzQ : Disjoint (range Q.z) (circleSet Q.D.lower ∪ circleSet Q.D.upper) :=
    disjoint_union_right.2
      ⟨(disjoint_of_isotopy (MOV.isSmoothCircleIsotopy_symm Hla)).mono_left subset_union_right,
        (disjoint_of_isotopy (MOV.isSmoothCircleIsotopy_symm Huc)).mono_left subset_union_right⟩
  obtain ⟨a', c', ha', hc', hx₁, hx₂, hx₃, M₁, M₂, M₃, M₄⟩ :=
    exists_witnessed_segments hQ (finite_range Q.z) hzQ hfa hfc hx hadm Hla Huc
  have hend : ∀ {x y s : Fin Q.D.d → Circle → Q.D.Surface},
      IsWitnessedMove Q.D (range Q.z) x y s → ∀ i, Q.z i ∉ circleSet s :=
    fun {x y s} ⟨_, _, _, hiso⟩ i =>
      disjoint_left.1 (disjoint_of_isotopy hiso) (Or.inl (Or.inr (mem_range_self i)))
  have hfu : ∀ i, Q.z i ∉ circleSet Q.D.upper := fun i =>
    disjoint_left.1 (disjoint_union_right.1 hzQ).2 (mem_range_self i)
  obtain ⟨V₁, h₁⟩ := areEquivalentForGoodPaths_of_witnessedMove_lower I Q
    (isDiagramFamily_upper Q.D) (isDiagramFamily_lower Q.D) ha' Q.D.transverse hx₁ hfu M₁ hVQ
  obtain ⟨V₂, h₂⟩ := areEquivalentForGoodPaths_of_witnessedMove I Q ha'
    (isDiagramFamily_upper Q.D) hc' hx₁ hx₂ (hend M₁) M₂ V₁
  obtain ⟨V₃, h₃⟩ := areEquivalentForGoodPaths_of_witnessedMove_lower I Q hc' ha' hfa hx₂ hx₃
    (hend M₂) M₃ V₂
  obtain ⟨V₄, h₄⟩ := areEquivalentForGoodPaths_of_witnessedMove I Q hfa hc' hfc hx₃ hx
    (hend M₃) M₄ V₃
  have hPe : AreEquivalentForGoodPaths comp IsGood P (Q.withDiagramFamilies hfa hfc hx) :=
    areEquivalentForGoodPaths_of_biholomorphism (I.refl P hP) (I.refl _ V₄) e hal hcu
      (fun i => (hm i).1.symm) (fun i => (hm i).2.symm) (I.valid _ V₄)
  have hQe := ((h₁.trans h₂ (I.good _ V₁) (I.valid _ V₁)).trans h₃ (I.good _ V₂)
    (I.valid _ V₂)).trans h₄ (I.good _ V₃) (I.valid _ V₃)
  exact hPe.trans hQe.symm (I.good _ V₄) (I.valid _ V₄)

end FloerAnalysis.Link.LinkPointed

end
