/-
Lemmas only: the homology read on a diagram with two basepoints as the groups of a graded part.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.FilteredMaps
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.Grid.TileSurface.TildeTop
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.PathIndependence

/-!
# The groups of one level

On a graded part a holomorphic disc that avoids the basepoints keeps the Alexander grading exactly
when it avoids the marks too.  So the groups of the generators with one Alexander grading are those
of the signed count of the discs that avoid the basepoints and the marks.  In particular the
homology read on a diagram of a knot with two basepoints consists of such groups.

## Main definitions

* `ComparisonTheorems.HatHomology.gradedPart`: all generators of a diagram with two basepoints.

## Main results

* `ComparisonTheorems.HatHomology.GradedPart.nonempty_group_singleton`: the groups of one level.
* `ComparisonTheorems.HatHomology.nonempty_group_linearEquiv_piece`: the homology of a knot.
-/

open scoped Manifold ContDiff
open Set Finsupp HeegaardFloer FloerAnalysis FarFloer.Signs
open FarFloer.Based (IsHatClass Systems hatSigned exists_metric_forall_domain_nonneg_and_energy_le)
open FarFloer.Sutured (restrictMap restrictMap_single)
open FurtherNotions.KnotFloer (IsHatHomology differential_single_apply)

noncomputable section

namespace ComparisonTheorems.HatHomology

namespace GradedPart

variable {D : PointedDiagram} {z : Finset D.Surface} (N : GradedPart (toBasedDiagram D) z)
  (hz : ∀ p ∈ z, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) {A : AnalyticData D}
  (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

include hz in
/-- **Discs that keep the level.**  Between generators with one Alexander grading the disks that
avoid the basepoints avoid the marks. -/
theorem signedCount_isHatClass_eq (hJ : A.IsPath J) {x y : D.Generator} (hx : x ∈ N.gens)
    (h : N.alexander y = N.alexander x) :
    o.signedCount J x y (IsHatClass (toBasedDiagram D) x y) =
      o.signedCount J x y (IsBlockedClass D z x y) := by
  refine finsum_congr fun φ => ?_
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  by_cases hφ : IsHatClass (toBasedDiagram D) x y φ
  · rw [if_pos hφ]
    by_cases hne : (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty
    · refine (if_pos ⟨fun ν hν => (hφ.1 ν).1 hν, hφ.2, fun p hp => ?_⟩).symm
      obtain ⟨O, u, hu, -⟩ := hne
      obtain ⟨g, hg⟩ := exists_metric_forall_domain_nonneg_and_energy_le (toBasedDiagram D)
      obtain ⟨f, hf, hf0, -⟩ := (hg (toBasedData A) J hJ x y φ).1 u hu
      have hoff : ∀ q ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j),
          q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun q hq => hq
      have hfw : ∀ i, f (D.w i) = 0 := fun i =>
        (hφ.2 i _).1 ((hf _ (hoff _ (D.w_notMem i)) _).2 rfl)
      have key := (N.sub_eq hx hμ hf).2
      rw [h, sub_self, Finset.sum_eq_zero fun i _ => hfw i, sub_zero] at key
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun q hq => hf0 q (hz q hq)).1 key.symm p hp
      exact fun n => (hf p (hoff p (hz p hp)) n).trans (by rw [hp0, eq_comm])
    · rw [not_nonempty_iff_eq_empty.1 hne, finsum_mem_empty, ite_self]
  · rw [if_neg hφ, if_neg fun hb : IsBlockedClass D z x y φ =>
      hφ ⟨fun ν => ⟨hb.1 ν, fun hν => hν ▸ hb.1 μ hμ ▸ hμ⟩, hb.2.1⟩]

include hz in
/-- Disks that avoid the basepoints and the marks keep the part and its Alexander grading. -/
theorem mem_and_alexander_eq_of_blocked {x y : D.Generator} (hx : x ∈ N.gens)
    (h : o.signedCount J x y (IsBlockedClass D z x y) ≠ 0) :
    y ∈ N.gens ∧ N.alexander y = N.alexander x := by
  obtain ⟨φ, ⟨-, hw, hφ⟩, -⟩ := FarFloer.SuturedNotTaut.exists_class_of_signedCount_ne_zero o h
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hfw : ∀ i, f (D.w i) = 0 := fun i => (hw i _).1 ((hf _ (D.w_notMem i) _).2 rfl)
  have hfz : ∀ p ∈ z, f p = 0 := fun p hp => (hφ p hp _).1 ((hf _ (hz p hp) _).2 rfl)
  have key := (N.sub_eq hx hμ hf).2
  rw [Finset.sum_eq_zero fun i _ => hfw i, Finset.sum_eq_zero hfz, sub_self] at key
  exact ⟨N.mem_of_class φ hx, (sub_eq_zero.1 key).symm⟩

/-- The generators of one level in one Maslov grading. -/
theorem image_levels_singleton (i k : ℤ) :
    (fun x : ↥(N.levels {i}) => x.1.1) '' {x | N.maslov x.1.1 = k} =
      {x | x ∈ N.gens ∧ N.maslov x = k ∧ N.alexander x = i} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2.1, hy, y.2.2⟩
  · rintro ⟨hx, hk, hi⟩
    exact ⟨⟨⟨x, mem_univ _⟩, hx, hi⟩, hk, rfl⟩

include hz in
/-- On one level the disks off the basepoints and the marks are those off the basepoints. -/
theorem blockedDifferential_lmapDomain (hJ : A.IsPath J) (i : ℤ) (v : ↥(N.levels {i}) →₀ ℤ) :
    blockedDifferential z o J (lmapDomain ℤ ℤ (fun x => x.1.1) v) = lmapDomain ℤ ℤ (fun x => x.1.1)
      (restrictMap (N.levels {i}) (N.levels {i}) (hatSigned (A := toBasedData A) o J) v) := by
  have hv : Function.Injective fun x : ↥(N.levels {i}) => x.1.1 := fun x y h =>
    Subtype.ext (Subtype.ext h)
  refine LinearMap.congr_fun (f := blockedDifferential z o J ∘ₗ lmapDomain ℤ ℤ _)
    (g := lmapDomain ℤ ℤ _ ∘ₗ restrictMap _ _ (hatSigned (A := toBasedData A) o J))
    (lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)) v
  change blockedDifferential z o J (mapDomain _ (single x 1)) y =
    mapDomain _ (restrictMap _ _ _ (single x 1)) y
  rw [mapDomain_single, blockedDifferential_single_apply]
  by_cases hy : y ∈ range fun x : ↥(N.levels {i}) => x.1.1
  · obtain ⟨y, rfl⟩ := hy
    rw [mapDomain_apply hv, restrictMap_single, FarFloer.Sutured.hatSigned_single]
    exact (N.signedCount_isHatClass_eq hz o hJ x.2.1 (y.2.2.trans x.2.2.symm)).symm
  · rw [mapDomain_of_notMem_range _ _ hy]
    by_contra hne
    obtain ⟨h₁, h₂⟩ := N.mem_and_alexander_eq_of_blocked hz o x.2.1 hne
    exact hy ⟨⟨⟨y, mem_univ _⟩, h₁, h₂.trans x.2.2⟩, rfl⟩

include hz in
/-- **The groups of one level** are those of the discs off the basepoints and the marks. -/
theorem nonempty_group_singleton (hJ : A.IsPath J) (i m : ℤ) :
    Nonempty (N.group (A := toBasedData A) o J {i} m ≃ₗ[ℤ] supportedHomology
      (blockedDifferential z o J) {x | x ∈ N.gens ∧ N.maslov x = m ∧ N.alexander x = i}
      {x | x ∈ N.gens ∧ N.maslov x = m + 1 ∧ N.alexander x = i}) := by
  have key := Grid.nonempty_cyclesModBoundaries_map_equiv
    (restrictMap (N.levels {i}) (N.levels {i}) (hatSigned (A := toBasedData A) o J))
    (blockedDifferential z o J) (lmapDomain ℤ ℤ fun x => x.1.1)
    (mapDomain_injective fun x y h => Subtype.ext (Subtype.ext h))
    (N.blockedDifferential_lmapDomain hz o hJ i) (supported ℤ ℤ {x | N.maslov x.1.1 = m})
    (supported ℤ ℤ {x | N.maslov x.1.1 = m + 1})
  rwa [lmapDomain_supported, lmapDomain_supported, N.image_levels_singleton,
    N.image_levels_singleton] at key

end GradedPart

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  (hd : 0 < D.genus + 1 - 1) {z : D.Surface} {M A : D.Generator → ℤ}

/-- The gradings of a diagram with two basepoints make all its generators a graded part. -/
def gradedPart (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z M A) :
    GradedPart (toBasedDiagram (AnalyticBridge.pointed D hd)) {z} where
  gens := univ
  maslov := M
  alexander := A
  mem_of_class _ _ := mem_univ _
  sub_eq {x y φ μ f} _ hμ hf := by
    have hw := (hf _ ((AnalyticBridge.pointed D hd).w_notMem (0 : Fin 1)) _).2 rfl
    have hsum : ∑ i, f ((AnalyticBridge.pointed D hd).w i) = f D.basepoint :=
      Fin.sum_univ_one fun _ => f D.basepoint
    rw [hsum, Finset.sum_singleton]
    exact ⟨h.1 x y φ μ _ hμ hw, h.2 x y φ _ _ hw ((hf z hz _).2 rfl)⟩

/-- **The homology read on a diagram with two basepoints** is that of the levels of its graded
part. -/
theorem nonempty_group_linearEquiv_piece (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z M A) (or : D.Orientations) {J : D.StructurePath}
    (hJ : (AnalyticBridge.data D hd).IsPath J) (e i : ℤ) :
    Nonempty ((gradedPart hd hz h).group (A := toBasedData (AnalyticBridge.data D hd)) or J {i} e
      ≃ₗ[ℤ] IsHatHomology.piece (IsHatHomology.differential SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J
        (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) ℤ) M A e i) := by
  have hδ : IsHatHomology.differential SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z J (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) ℤ =
      blockedDifferential (D := AnalyticBridge.pointed D hd) {z} or J :=
    lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y =>
      (differential_single_apply D hd or J ℤ x y).trans (Int.cast_id ..))
  let N := gradedPart hd hz h
  have hs : ∀ k, {x | x ∈ N.gens ∧ N.maslov x = k ∧ N.alexander x = i} =
      {x | M x = k ∧ A x = i} := fun k => Set.ext fun x => and_iff_right (mem_univ x)
  have f := N.nonempty_group_singleton (fun p hp => Finset.mem_singleton.1 hp ▸ hz)
    (A := AnalyticBridge.data D hd) or hJ i e
  rw [hs, hs] at f
  exact hδ ▸ f

end ComparisonTheorems.HatHomology

end
