/-
Insertions in a box as links planar over coordinates.
-/
import Canon.Bridge.Proofs.Export.Skein.BoxDrawing
import Canon.Bridge.Proofs.Export.Skein.BoxField
import Canon.Bridge.Proofs.Export.Skein.NegligibleFlatBands

/-!
# Insertions in a box as planar links

Bands flat in a box around drawings of the diagrams, with one set and the same cores outside the
unit cube, are isotopic to links that agree off one coordinate space and are planar there along
drawings without circles with straight tails.

## Main results

* `Export.exists_planar_links_of_box`
-/

open Set Function Module
open scoped Manifold ContDiff
open Canon.Skein (IsPositiveEmbedding IsPlanarTangle vertical)
open Canon.Skein.BoxAlgebra
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open TemperleyLiebB (Diagram)

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}

/-- **Insertions are planar.**  Flat bands around drawings of the diagrams, equal outside the unit
cube, give links equal off coordinates of space and planar there along drawings with straight
tails, with the classes of the sets of the bands. -/
theorem exists_planar_links_of_box [Nonempty (Diagram m n)] (hE : finrank ℝ E = 3)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hsm : ContMDiff (𝓡 3) I ∞ φ)
    (hpr : (Manifold.Orientation.euclidean 3).Preserves o φ) (hinj : Injective φ)
    (hx : ∀ i, |x i| < 1) (hy : ∀ j, |y j| < 1)
    {k : Diagram m n → ℕ} {b : ∀ D, Fin (k D) → ℝ × ℝ → M}
    (hb : ∀ D, Skein.IsBandFamily I (b D)) (hflat : ∀ D, IsFlatInBox φ (b D))
    {T : Diagram m n → Set (ℝ × ℝ)} (hT : ∀ D, IsSquareDrawing x y D (T D))
    (hcore : ∀ D, centreLines (b D) ∩ range φ =
      (fun w => φ (boxPlane w)) '' (T D ∪ boxTails x y))
    (hout : ∀ D D', centreLines (b D) \ φ '' {q | ∀ a, |q a| ≤ 1} =
        centreLines (b D') \ φ '' {q | ∀ a, |q a| ≤ 1} ∧
      Skein.bandSet (b D) \ φ '' {q | ∀ a, |q a| ≤ 1} =
        Skein.bandSet (b D') \ φ '' {q | ∀ a, |q a| ≤ 1}) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (L : Diagram m n → Canon.FramedLink I M)
      (S : Diagram m n → Set (ℝ × ℝ)), IsPositiveEmbedding o.toOther ψ ∧
      (∀ D D', AgreesOff ψ (L D) (L D')) ∧
      ∀ D, IsPlanarTangle x y (-1) 1 (S D) (Diagram.toMatching D) 0 ∧ (∀ w ∈ S D, |w.1| < 1) ∧
        IsPlanarOver ψ (L D) (S D ∪ stripTails x y) ∧
        ∀ U : Skein.FramedLink I M, (U : Set M) = Skein.bandSet (b D) →
          Skein.OtherBridge.linkClass (L D) =
            Quotient.mk (Skein.FramedLink.isotopySetoid I M) U := by
  obtain ⟨D₀⟩ := ‹Nonempty (Diagram m n)›
  have hφ : IsPositiveEmbedding o.toOther φ :=
    Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving hsm hinj (by
      rw [← Manifold.Orientation.toOther_euclidean]
      exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hpr)
  have hcore' : ∀ D, coreSet (b D) ∩ range φ = (φ ∘ flatPt) '' (T D ∪ stripTails x y) :=
    fun D => (hcore D).trans (by rw [boxPlane_eq_flatPt, boxTails_eq_stripTails]; rfl)
  have hT1 : ∀ D, ∀ w ∈ T D, |w.1| < 1 := fun D => (hT D).abs_fst_lt hx hy
  have hnear : ∀ D (w : ℝ × ℝ), |w.2| < 2 → φ (flatPt w) ∈ coreSet (b D) → |w.1| < 1 := by
    intro D w _ hw
    obtain ⟨v, hv, hvw⟩ := (hcore' D).subset ⟨hw, mem_range_self _⟩
    obtain rfl := injective_flatPt (hinj hvw)
    rcases hv with hv | ⟨-, i, hi⟩ | ⟨-, j, hj⟩
    exacts [hT1 D v hv, hi ▸ hx i, hj ▸ hy j]
  obtain ⟨W, hWv, hWt⟩ := exists_box_field hE hφ (hb D₀) (hflat D₀) (hnear D₀)
  have hW : ∀ D, IsTransverseField I (b D) W := fun D =>
    hWt (b D) (hb D) (hflat D) (hnear D) (hout D D₀).1 (hout D D₀).2
  obtain ⟨ψ, hψ, hs⟩ := exists_isSubChart hφ (f := id) (g := boxLevel) contDiff_id
    contDiff_boxLevel (fun t => by simp) deriv_boxLevel_pos
  have hvert : ∀ u, W (ψ (flatPt u)) = mfderiv (𝓡 3) I ψ (flatPt u) vertical := fun u => by
    rw [hs.flatPt_eq u, hWv _ (abs_boxLevel_lt u.2)]
    exact (congrArg (fun z : TangentBundle I M => (show E from z.2)) (hs.framed_flatPt hφ u)).symm
  have hcube : φ '' {q | ∀ a, |q a| ≤ 1} ⊆ range ψ := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨!₂[q 0, boxLevelInv (q 1), q 2], ?_⟩
    rw [hs.eq, comp_apply]
    congr 1
    ext a
    fin_cases a <;> simp [Canon.verticalShear, Canon.planeProj, boxLevel_boxLevelInv (hq 1)]
  choose L hLi hLs using fun D => (hW D).exists_fieldLink (hb D).isBandGerm
  choose S hS hS1 hpre using fun D => exists_preimage_boxLevel (hT D).isPlanarTangle (hT1 D)
  refine ⟨ψ, L, S, hψ, fun D D' => ?_, fun D => ⟨hS D, hS1 D, ?_, fun U hU =>
    linkClass_eq_mk_of_bandLink (hb D) (hLi D) hU⟩⟩
  · rw [AgreesOff, hLs D, hLs D']
    ext v
    constructor <;> rintro ⟨⟨z, hz, rfl⟩, hr⟩
    · exact ⟨⟨z, ((hout D D').1.subset ⟨hz, fun h => hr (hcube h)⟩).1, rfl⟩, hr⟩
    · exact ⟨⟨z, ((hout D' D).1.subset ⟨hz, fun h => hr (hcube h)⟩).1, rfl⟩, hr⟩
  · refine isPlanarOver_of_field (hLs D) hvert ?_
    rw [← hpre D]
    ext z
    constructor
    · rintro ⟨hz, hr⟩
      obtain ⟨w, hw, rfl⟩ := (hcore' D).subset ⟨hz, hs.range_subset hr⟩
      obtain ⟨u, rfl⟩ := (hs.mem_range_iff hφ).1 hr
      exact ⟨u, hw, hs.flatPt_eq u⟩
    · rintro ⟨u, hu, rfl⟩
      have h := (hcore' D).superset ⟨_, hu, rfl⟩
      exact ⟨by rw [comp_apply, hs.flatPt_eq u]; exact h.1, mem_range_self _⟩

end Export

end
