/-
The absolute grading is the one that is constructed from the three-sphere.
-/
import Canon.Lemmas.AdditionalLemmas.AbsoluteGrading.Proofs.TriangleFrom
import Canon.Lemmas.AdditionalLemmas.AbsoluteGrading.Proofs.Uniqueness
import Canon.Lemmas.FloerTheory.CorrectionTerm.SingleGenerator
import Canon.Lemmas.FloerTheory.TorsionGrading.Proofs.Indeterminacy
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.NonzeroPlus

/-!
# The absolute grading from its construction

The properties of an absolute grading determine the degrees that the construction from the
three-sphere gives: its normalisation and its cobordisms fix them along triangles of two-handles,
and an isomorphism of `HF⁺` between two diagrams fixes them because `HF⁺` is neither zero nor
unbounded below.  The construction reaches every generator of a structure with torsion first Chern
class, in positive genus: chains of dual systems join all diagrams of rational homology spheres of
one genus, and one more triangle leads to the given diagram.

See more: Ozsváth and Szabó, *Holomorphic triangles and invariants for smooth four-manifolds*,
Section 7.

## Main results

* `AdditionalLemmas.AbsoluteGrading.isAbsoluteGrading_iff_hasConstructedDegrees`,
  `AdditionalLemmas.AbsoluteGrading.isRationalGrading_iff_hasConstructedDegrees`: the gradings are the
  families of the constructed degrees.
-/

open scoped Manifold ContDiff Polynomial
open Set Function HeegaardFloer FloerAnalysis Manifold3
open FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement FloerTheory.GradingDefect
open FloerTheory.CorrectionTerm (hasPlusDegree_congr hasPlusDegree_shift)

noncomputable section

namespace AdditionalLemmas.AbsoluteGrading

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}
  {deg d : DegreeFamily}

section Shift

variable {D : AnalyticDiagram o}

/-- Two lifts of the relative grading on one structure differ by one number. -/
theorem exists_shift_of_isLiftedGrading (h : ∃ M a, IsLiftedGrading deg D s M a)
    (h' : ∃ M a, IsLiftedGrading d D s M a) :
    ∃ δ : ℚ, ∀ x ∈ D.spinGenerators s, d D x = deg D x + δ := by
  obtain ⟨M, a, hM⟩ := h
  obtain ⟨M', a', hM'⟩ := h'
  rcases (D.spinGenerators s).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
  · exact ⟨0, fun x hx => absurd hx (h0 ▸ notMem_empty x)⟩
  have hi := FloerTheory.TorsionGrading.gradingIndeterminacy_eq_zero hM.3 D
    (subset_refl (D.spinGenerators s))
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves (RationalGrading.basepoint_mem_offCurves D)
  refine ⟨d D y - deg D y, fun x hx => ?_⟩
  obtain ⟨φ⟩ := (SpinClass.mem_spinGenerators_iff_joined D hy).1 hx
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hwa hwb φ
  have e := hM.1 y hy x hx φ μ n hμ hn
  have e' := hM'.1 y hy x hx φ μ n hμ hn
  rw [show gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint (D.spinGenerators s) = 0 from hi, Nat.cast_zero,
    Int.modEq_zero_iff] at e e'
  have e'' : (M y : ℚ) - M x = M' y - M' x := by exact_mod_cast e.trans e'.symm
  rw [hM.2 x hx, hM.2 y hy, hM'.2 x hx, hM'.2 y hy]
  linarith

/-- Degrees of non-zero homogeneous classes are bounded below. -/
theorem exists_le_of_hasPlusDegree (h : ∃ M a, IsLiftedGrading deg D s M a) (J : D.StructurePath) :
    ∃ b : ℚ, ∀ q g, g ≠ 0 → HasPlusDegree deg D s J q g → b ≤ q := by
  obtain ⟨M, a, hM⟩ := h
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hi := FloerTheory.TorsionGrading.gradingIndeterminacy_eq_zero hM.3 D
    (subset_refl (D.spinGenerators s))
  obtain ⟨m, hm⟩ := (finite_range M).bddBelow
  refine ⟨m + a, fun q g hg hq => ?_⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_of_ne_zero hg
  obtain ⟨k, hk, rfl⟩ := (hasPlusDegree_iff hi hx₀ hM q g).1 hq
  obtain ⟨x, hx⟩ := FloerTheory.exists_le_of_mem_piece (GradedTower.isGradedBy_levelCount J hM.1 hi)
    hk hg
  have : m ≤ k := (hm (mem_range_self x.1)).trans hx
  have : (m : ℚ) ≤ k := by exact_mod_cast this
  linarith

/-- A number by which a set with a lower bound is shifted to itself is zero. -/
theorem eq_zero_of_forall_mem_iff_add_mem {S : Set ℚ} (hne : S.Nonempty) (hb : BddBelow S) {δ : ℚ}
    (h : ∀ q, q ∈ S ↔ q + δ ∈ S) : δ = 0 := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨b, hb⟩ := hb
  have key : ∀ ε : ℚ, ε < 0 → (∀ p ∈ S, p + ε ∈ S) → False := fun ε hε hS => by
    have hn : ∀ n : ℕ, q + n * ε ∈ S := fun n => by
      induction n with
      | zero => simpa using hq
      | succ n ih =>
        have := hS _ ih
        rwa [add_assoc, ← add_one_mul, ← Nat.cast_succ] at this
    obtain ⟨n, hn'⟩ := Archimedean.arch (q - b + 1) (neg_pos.2 hε)
    have := hb (hn n)
    rw [nsmul_eq_mul] at hn'
    linarith
  rcases lt_trichotomy δ 0 with h0 | h0 | h0
  · exact (key δ h0 fun p hp => (h p).1 hp).elim
  · exact h0
  · exact (key (-δ) (neg_lt_zero.2 h0) fun p hp => (h _).2 (by simpa using hp)).elim

end Shift

/-- Degrees that agree with an absolute grading at the generators of structures with torsion first
Chern class, in positive genus, are one. -/
theorem isAbsoluteGrading_congr (hdeg : IsAbsoluteGrading deg)
    (h : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
      (s : Manifold.VectorFieldClass (𝓡 3) Y), 0 < D.genus → HasTorsionChernClass o s →
        ∀ x ∈ D.spinGenerators s, d D x = deg D x) : IsAbsoluteGrading d := by
  refine isAbsoluteGrading_iff.2 ⟨fun D s hg hs => ?_, fun s D D' hs hg hg' hD hD' => ?_,
    fun {o} D s hg hD => ?_, fun D D' s s' e h' c n x y θ p ψ r F hs hs' hx hy hg => ?_,
    fun D D' s s' f a b x x₁ x₂ θ₁ θ₂ hs hs' hg hsum hx hx₁ hx₂ => ?_⟩
  · obtain ⟨M, a, hM⟩ := hdeg.lifts D s hg hs
    exact ⟨M, a, hM.1, fun x hx => (h D s hg hs x hx).trans (hM.2 x hx), hM.3⟩
  · refine AnalyticDiagram.holdsForGenericPath_mono (hdeg.diagrams s D D' hs hg hg' hD hD')
      fun J hJ => AnalyticDiagram.holdsForGenericPath_mono hJ fun J' hJ' => ?_
    obtain ⟨φ, hφ⟩ := hJ'
    exact ⟨φ, fun q g => (hasPlusDegree_congr (h D s hg hs) J q g).trans
      ((hφ q g).trans (hasPlusDegree_congr (h D' s hg' hs) J' q (φ g)).symm)⟩
  · have hs := hasTorsionChernClass_of_isRationalHomologySphere o
      (isRationalHomologySphere_of_homeomorph_sphere
        (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) s
    refine AnalyticDiagram.holdsForGenericPath_mono (hdeg.sphere D s hg hD) fun J hJ => ?_
    unfold HasPlusBottomZero at hJ ⊢
    simpa only [hasPlusDegree_congr (h D s hg hs) J] using hJ
  · rw [h D s hg hs x hx, h D' s' (by omega) hs' y hy]
    exact hdeg.cobordisms.1 D D' s s' e h' c n x y θ p ψ r F hs hs' hx hy hg
  · have hg' : 0 < D'.genus := by have := hsum.1; omega
    rw [h D s hg hs x hx, h D' s' hg' hs' x₁ hx₁, h D' s' hg' hs' x₂ hx₂]
    exact hdeg.cobordisms.2 D D' s s' f a b x x₁ x₂ θ₁ θ₂ hs hs' hg hsum hx hx₁ hx₂

/-- **Constructed degrees are those of every absolute grading.** -/
theorem IsConstructedDegree.deg_eq (hdeg : IsAbsoluteGrading deg) {D : AnalyticDiagram o}
    {x : D.Generator} {q : ℚ} (h : IsConstructedDegree D x q) : deg D x = q := by
  induction h with
  | @sphere o D s d x hg hd h hx =>
    have hS := isRationalHomologySphere_of_homeomorph_sphere
      (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    obtain ⟨δ, hδ⟩ := exists_shift_of_isLiftedGrading hd
      (hdeg.lifts D s hg (hasTorsionChernClass_of_isRationalHomologySphere o hS s))
    obtain ⟨J, ⟨⟨g, hne, hq⟩, hl⟩, ⟨g', hne', hq'⟩, hl'⟩ :=
      FlavourLevels.exists_path D (AnalyticDiagram.holdsForGenericPath_and h
        (hdeg.sphere D s hg (RationalGrading.isAdmissibleFor hS D .plus s)))
    have e₁ : 0 ≤ 0 + δ := hl' ⟨g, hne, hasPlusDegree_shift hδ hq⟩
    have e₂ : 0 ≤ 0 + -δ := hl ⟨g', hne',
      hasPlusDegree_shift (deg := deg) (deg' := d) (fun x hx => by rw [hδ x hx]; ring) hq'⟩
    rw [hδ x hx, show δ = 0 by linarith, add_zero]
  | twoHandles hg hs hs' hx hy h _ ih =>
    have := h.sub_eq hdeg.cobordisms hs hs' hx hy hg
    linarith
  | @diagram Y _ _ _ _ _ _ Y' _ _ _ _ _ _ o o' D D' s s' d x y Φ hΦ hss' hg hg' hD hD' hd hd' h hx
      hy _ ih =>
    obtain ⟨M, a, hM⟩ := id hd
    obtain ⟨M', a', hM'⟩ := id hd'
    obtain ⟨δ₀, hδ₀⟩ := exists_shift_of_isLiftedGrading hd (hdeg.lifts D s hg hM.3)
    obtain ⟨δ, hδ⟩ := exists_shift_of_isLiftedGrading hd' (hdeg.lifts D' s' hg' hM'.3)
    obtain rfl : δ₀ = 0 := by linarith [hδ₀ x hx]
    suffices -δ = 0 by rw [hδ y hy]; linarith
    obtain ⟨J, h₁, h₂⟩ := FlavourLevels.exists_path D (AnalyticDiagram.holdsForGenericPath_and h
      (hdeg.invariant Φ s s' D D' hΦ hss' hM.3 hg hg' hD hD'))
    obtain ⟨J', ⟨⟨φ, hφ⟩, ψ, hψ⟩, g, hgne⟩ := FlavourLevels.exists_path D'
      (AnalyticDiagram.holdsForGenericPath_and (AnalyticDiagram.holdsForGenericPath_and h₁ h₂)
        (FloerTheory.TorsionNonvanishing.hasNonzeroPlus D' s' hM'.3 hg' hD'))
    obtain ⟨g', q', hne, hq'⟩ := exists_ne_zero_hasPlusDegree
      (FloerTheory.TorsionGrading.gradingIndeterminacy_eq_zero hM'.3 D' subset_rfl) hM' hgne
    obtain ⟨b, hb⟩ := exists_le_of_hasPlusDegree hd' J'
    refine eq_zero_of_forall_mem_iff_add_mem
      (S := {q | ∃ g, g ≠ 0 ∧ HasPlusDegree d D' s' J' q g}) ⟨q', g', hne, hq'⟩
      ⟨b, fun q ⟨g, hg, hq⟩ => hb q g hg hq⟩ fun q => ⟨fun ⟨g, hg, hq⟩ => ?_, fun ⟨g, hg, hq⟩ => ?_⟩
    · refine ⟨ψ (φ.symm g), by simpa using hg, hasPlusDegree_shift (deg := deg) (deg' := d)
        (fun x hx => by rw [hδ x hx]; ring) ((hψ q _).1 ?_)⟩
      refine (hasPlusDegree_congr (fun x hx => by rw [hδ₀ x hx, add_zero]) J q _).2
        ((hφ q _).2 ?_)
      rwa [φ.apply_symm_apply]
    · refine ⟨φ (ψ.symm g), by simpa using hg, (hφ q _).1
        ((hasPlusDegree_congr (fun x hx => by rw [hδ₀ x hx, add_zero]) J q _).1 ((hψ q _).2 ?_))⟩
      rw [ψ.apply_symm_apply]
      simpa using hasPlusDegree_shift hδ hq

/-- An absolute grading carries constructed degrees along diffeomorphisms. -/
theorem IsConstructedDegree.of_diffeomorph [ConnectedSpace Y] [ConnectedSpace Y']
    (hdeg : IsAbsoluteGrading deg) {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hss' : IsCarriedBy Φ s s')
    (hY : IsRationalHomologySphere (𝓡 3) Y) (hY' : IsRationalHomologySphere (𝓡 3) Y')
    (hg : 0 < D.genus) (hg' : 0 < D'.genus) {x : D.Generator} {y : D'.Generator}
    (hx : x ∈ D.spinGenerators s) (hy : y ∈ D'.spinGenerators s')
    (h : IsConstructedDegree D x (deg D x)) : IsConstructedDegree D' y (deg D' y) := by
  have hs := hasTorsionChernClass_of_isRationalHomologySphere o hY s
  have hD := RationalGrading.isAdmissibleFor hY D .plus s
  have hD' := RationalGrading.isAdmissibleFor hY' D' .plus s'
  exact .diagram Φ hΦ hss' hg hg' hD hD' (hdeg.lifts D s hg hs)
    (hdeg.lifts D' s' hg' (hasTorsionChernClass_of_isRationalHomologySphere o' hY' s'))
    (hdeg.invariant Φ s s' D D' hΦ hss' hs hg hg' hD hD') hx hy h

/-- **The construction reaches every rational homology sphere.** -/
theorem isConstructedDegree_of_isRationalHomologySphere (hdeg : IsAbsoluteGrading deg)
    (hY : IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    {x : D.Generator} (hx : x ∈ D.spinGenerators s) : IsConstructedDegree D x (deg D x) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : DegreeFamily, ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y]
      [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (x : D.Generator),
      f D x = if IsConstructedDegree D x (deg D x) then 0 else 1 :=
    ⟨fun ⦃Y⦄ [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      ⦃o : Manifold.Orientation (𝓡 3) Y⦄ (D : AnalyticDiagram o) x =>
        if IsConstructedDegree D x (deg D x) then 0 else 1, fun _ _ => rfl⟩
  have hf0 : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y]
      [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (x : D.Generator),
      f D x = 0 ↔ IsConstructedDegree D x (deg D x) := fun D x => by simp [hf]
  have hdef : IsDefect f :=
    { eq_of_mem := fun {Y} _ _ _ _ _ {o} D t hY hg x hx y hy => by
        have : ConnectedSpace Y := hY.2.2.2.2.1
        have key : ∀ {x y}, x ∈ D.spinGenerators t → y ∈ D.spinGenerators t →
            IsConstructedDegree D x (deg D x) → IsConstructedDegree D y (deg D y) := fun hx hy h =>
          h.of_diffeomorph hdeg (Diffeomorph.refl (𝓡 3) Y ∞) o.preserves_diffeomorph_refl
            (FloerTheory.CorrectionTerm.isCarriedBy_refl t) hY hY hg hg hx hy
        rw [hf, hf]
        exact if_congr ⟨key hx hy, key hy hx⟩ rfl rfl
      transport := fun {Y} _ _ _ _ _ {Y'} _ _ _ _ _ _ _ Φ t t' D D' hY hY' hΦ ht hg hg' h y
          hy => by
        have : ConnectedSpace Y := hY.2.2.2.2.1
        have : ConnectedSpace Y' := hY'.2.2.2.2.1
        obtain ⟨x, hx⟩ := SpinClass.spinGenerators_nonempty D hY hg t
        exact (hf0 D' y).2
          (((hf0 D x).1 (h x hx)).of_diffeomorph hdeg Φ hΦ ht hY hY' hg hg' hx hy)
      sphere := fun {o} D t hg x hx => by
        have hS := isRationalHomologySphere_of_homeomorph_sphere
          (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        exact (hf0 D x).2 (.sphere hg
          (hdeg.lifts D t hg (hasTorsionChernClass_of_isRationalHomologySphere o hS t))
          (hdeg.sphere D t hg (RationalGrading.isAdmissibleFor hS D .plus t)) hx)
      twoHandles := fun {_} _ _ _ _ _ {_} _ _ _ _ _ {o o'} D D' t t' e h c n x y θ p ψ r F hY hY'
          hx hy hg he _ hc hp hT hθ hF hr h0 => by
        have ht := hasTorsionChernClass_of_isRationalHomologySphere o hY t
        have ht' := hasTorsionChernClass_of_isRationalHomologySphere o' hY' t'
        have hD : HasTriangleDegree D D' x y (triangleDegree r F) :=
          ⟨e, h, c, n, θ, p, ψ, r, F, he, hc, hp, hT, hθ, hF, hr, rfl⟩
        rw [hf0] at h0 ⊢
        rw [eq_add_of_sub_eq' (hD.sub_eq hdeg.cobordisms ht ht' hx hy hg)]
        exact .twoHandles hg ht ht' hx hy hD h0 }
  exact (hf0 D x).1 (eq_zero_of_spreadsInGenus hdef
    (spreadsInGenus_of_spreadsAlong (spreadsAlong_of_isDefect hdef)) o hY D hg s x hx)

/-- **An absolute grading consists of the constructed degrees.** -/
theorem hasConstructedDegrees (hdeg : IsAbsoluteGrading deg) : HasConstructedDegrees deg := by
  intro Y _ _ _ _ _ o D s hg hs x hx
  obtain ⟨Z, _, _, _, _, _, oZ, E, t, y, q, hZ, hE, hy, h⟩ :=
    exists_hasTriangleDegree_from D hg hs hx
  have ht := hasTorsionChernClass_of_isRationalHomologySphere oZ hZ t
  rw [eq_add_of_sub_eq' (h.sub_eq hdeg.cobordisms ht hs hy hx hE)]
  exact .twoHandles hE ht hs hy hx h
    (isConstructedDegree_of_isRationalHomologySphere hdeg hZ E hE hy)

/-- **Absolute gradings are the families of the constructed degrees.** -/
theorem isAbsoluteGrading_iff_hasConstructedDegrees :
    IsAbsoluteGrading deg ↔ HasConstructedDegrees deg := by
  refine ⟨hasConstructedDegrees, fun h => ?_⟩
  obtain ⟨deg₀, h₀⟩ := FloerTheory.TorsionNonvanishing.exists_isAbsoluteGrading
  exact isAbsoluteGrading_congr h₀ fun D s hg hs x hx => ((h D s hg hs x hx).deg_eq h₀).symm

/-- **Rational gradings are the families of the constructed degrees.** -/
theorem isRationalGrading_iff_hasConstructedDegrees :
    IsRationalGrading deg ↔ HasConstructedDegrees deg :=
  isAbsoluteGrading_iff.symm.trans isAbsoluteGrading_iff_hasConstructedDegrees

end AdditionalLemmas.AbsoluteGrading

end
