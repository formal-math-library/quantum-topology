/-
The boundary of a piece gluing, from the boundaries of the two pieces.
-/
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.SeamTriple

/-!
# The boundary of a piece gluing

Let `PA = U ∪ F`, `PB = F ∪ V` and `P = U ∪ V` be glued along the boundary `Y` of the three
pieces.  Off the piece `F` the manifolds `PA` and `PB` map into `P`; their images and the seam are
disjoint and cover `P`, and near the seam the maps carry the two-sided collars into that of `P`.

## Main results

* `BordismPresentation.Signature.exists_crease_maps`.
* `BordismPresentation.Signature.seamBicollar_crease`: the two halves of the collars over `F`.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB Manifold

noncomputable section

namespace BordismPresentation.Signature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {U : Type} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U] [T2Space U]
  {V : Type} [TopologicalSpace V] [ChartedSpace H V] [IsManifold I ∞ V] [T2Space V]
  {F : Type} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H PA] [IsManifold I ∞ PA]
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H PB] [IsManifold I ∞ PB]
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {cU : EuclideanHalfSpace 1 × Y → U} {cV : EuclideanHalfSpace 1 × Y → V}
  {cF : EuclideanHalfSpace 1 × Y → F}
  {oU : Manifold.Orientation I U} {oV : Manifold.Orientation I V}
  {oF oF' : Manifold.Orientation I F} {oPA : Manifold.Orientation I PA}
  {oPB : Manifold.Orientation I PB} {oP : Manifold.Orientation I P}
  {uA : U → PA} {ιA : F → PA} {ιB : F → PB} {vB : V → PB} {u : U → P} {v : V → P}

omit [TopologicalSpace V] [ChartedSpace H V] [IsManifold I ∞ V] [T2Space V] [TopologicalSpace PB]
  [ChartedSpace H PB] [IsManifold I ∞ PB] in
/-- The two-sided collars of the two pieces meet the piece `F` in the same points. -/
theorem seamBicollar_crease (hA : IsSeamGluing I J cU cF oU oF oPA uA ιA) {s : ℝ} (hs : 0 ≤ s)
    (y : Y) : ∃ z, ιA z = seamBicollar cU cF uA ιA (s, y) ∧
      ιB z = seamBicollar cF cV ιB vB (-s, y) := by
  refine ⟨cF (halfLineMk s, y), (seamBicollar_of_nonneg hA hs y).symm, ?_⟩
  rw [seamBicollar_of_nonpos_left cF cV ιB vB (neg_nonpos.2 hs), neg_neg]

/-- **The boundary of a piece gluing.** -/
theorem exists_crease_maps (hA : IsSeamGluing I J cU cF oU oF oPA uA ιA)
    (hB : IsSeamGluing I J cF cV oF' oV oPB ιB vB) (hP : IsSeamGluing I J cU cV oU oV oP u v)
    (hF : Nonempty F → Nonempty P) :
    ∃ (jA : PA → P) (jB : PB → P), (∀ w, jA (uA w) = u w) ∧ (∀ w, jB (vB w) = v w) ∧
      (∀ x, x ∉ range ιA → IsLocalDiffeomorphAt I I ∞ jA x ∧ oPA.PreservesAt oP jA x) ∧
      (∀ x, x ∉ range ιB → IsLocalDiffeomorphAt I I ∞ jB x ∧ oPB.PreservesAt oP jB x) ∧
      InjOn jA (range ιA)ᶜ ∧ InjOn jB (range ιB)ᶜ ∧
      (jA '' (range ιA)ᶜ ∪ jB '' (range ιB)ᶜ ∪
        seamBicollar cU cV u v '' {p | p.1 = 0} = univ ∧
        Disjoint (jA '' (range ιA)ᶜ) (jB '' (range ιB)ᶜ) ∧
        Disjoint (jA '' (range ιA)ᶜ ∪ jB '' (range ιB)ᶜ)
          (seamBicollar cU cV u v '' {p | p.1 = 0})) ∧
      (∀ s y, s < 0 → seamBicollar cU cV u v (s, y) = jA (seamBicollar cU cF uA ιA (s, y))) ∧
      ∀ s y, 0 < s → seamBicollar cU cV u v (s, y) = jB (seamBicollar cF cV ιB vB (s, y)) := by
  obtain ⟨⟨-, -⟩, ⟨hAi, -⟩, ⟨hAcov, hAeq⟩, hAl, -, -⟩ := hA
  obtain ⟨⟨-, -⟩, ⟨-, hBi⟩, ⟨hBcov, hBeq⟩, -, hBr, -⟩ := hB
  obtain ⟨⟨-, -⟩, ⟨hui, hvi⟩, ⟨hcov, heq⟩, hPl, hPr, -⟩ := hP
  have hmem : ∀ {W : Type} (c : EuclideanHalfSpace 1 × Y → W) (w : W),
      w ∈ c '' {p | p.1.1 0 = 0} ↔ ∃ y, w = c (halfLineMk 0, y) := fun c w =>
    mem_image_halfLine_zero_iff c w
  have hSA : ∀ w, uA w ∈ range ιA ↔ w ∈ cU '' {p | p.1.1 0 = 0} := fun w => by
    rw [hmem]
    refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨y, hy⟩ => ?_⟩
    · obtain ⟨y, hy, -⟩ := (hAeq w z).1 hz.symm
      exact ⟨y, hy⟩
    · exact ⟨_, ((hAeq w _).2 ⟨y, hy, rfl⟩).symm⟩
  have hSB : ∀ w, vB w ∈ range ιB ↔ w ∈ cV '' {p | p.1.1 0 = 0} := fun w => by
    rw [hmem]
    refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨y, hy⟩ => ?_⟩
    · obtain ⟨y, -, hy⟩ := (hBeq z w).1 hz
      exact ⟨y, hy⟩
    · exact ⟨_, (hBeq _ w).2 ⟨y, rfl, hy⟩⟩
  have hneA : Nonempty PA → Nonempty P := fun ⟨x⟩ => by
    rcases (hAcov.symm ▸ mem_univ x : x ∈ range uA ∪ range ιA) with ⟨w, -⟩ | ⟨z, -⟩
    · exact ⟨u w⟩
    · exact hF ⟨z⟩
  have hneB : Nonempty PB → Nonempty P := fun ⟨x⟩ => by
    rcases (hBcov.symm ▸ mem_univ x : x ∈ range ιB ∪ range vB) with ⟨z, -⟩ | ⟨w, -⟩
    · exact hF ⟨z⟩
    · exact ⟨v w⟩
  obtain ⟨jA, hjA, hjAl, hjAi, hjAr⟩ :=
    exists_side_map (oP := oP) hAcov hSA hAi hui hAl hPl hneA
  obtain ⟨jB, hjB, hjBl, hjBi, hjBr⟩ :=
    exists_side_map (oP := oP) ((union_comm _ _).trans hBcov) hSB hBi hvi hBr hPr hneB
  have hseam : seamBicollar cU cV u v '' {p | p.1 = 0} =
      range fun y => u (cU (halfLineMk 0, y)) := by
    ext p
    constructor
    · rintro ⟨⟨s, y⟩, hs, rfl⟩
      obtain rfl : s = 0 := hs
      exact ⟨y, by simp [seamBicollar]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(0, y), rfl, by simp [seamBicollar]⟩
  refine ⟨jA, jB, hjA, hjB, hjAl, hjBl, hjAi, hjBi, ⟨?_, ?_, ?_⟩, fun s y hs => ?_,
    fun s y hs => ?_⟩
  · rw [hjAr, hjBr, hseam]
    refine eq_univ_of_forall fun p => ?_
    rcases (hcov.symm ▸ mem_univ p : p ∈ range u ∪ range v) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ cU '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (hmem cU w).1 hw
        exact Or.inr ⟨y, rfl⟩
      · exact Or.inl (Or.inl ⟨w, hw, rfl⟩)
    · by_cases hw : w ∈ cV '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (hmem cV w).1 hw
        exact Or.inr ⟨y, (heq _ _).2 ⟨y, rfl, rfl⟩⟩
      · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
  · rw [hjAr, hjBr, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, -, hb⟩
    obtain ⟨y, hy, -⟩ := (heq a b).1 hb.symm
    exact ha ((hmem cU a).2 ⟨y, hy⟩)
  · rw [hjAr, hjBr, hseam, Set.disjoint_right]
    rintro _ ⟨y, rfl⟩ (⟨a, ha, he⟩ | ⟨b, hb, he⟩)
    · exact ha ((hmem cU a).2 ⟨y, hui he⟩)
    · obtain ⟨y', -, hy'⟩ := (heq _ b).1 he.symm
      exact hb ((hmem cV b).2 ⟨y', hy'⟩)
  · simp only [seamBicollar, if_pos hs.le, hjA]
  · simp only [seamBicollar, if_neg (not_le.2 hs), hjB]

end BordismPresentation.Signature
