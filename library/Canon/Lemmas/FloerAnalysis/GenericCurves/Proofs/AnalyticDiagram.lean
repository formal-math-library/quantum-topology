/-
The surface of every pointed Heegaard diagram has a generic complex structure.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.Relocation
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.Pushforward
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity

/-!
# Analytic data with a generic complex structure

The complex structure on the surface of a pointed Heegaard diagram can be chosen such that the
constant path at the complex structure of the symmetric product is generic, the discs of index one
have clean curves, and the others are limits of discs with clean curves.  The handlebodies, the
circles and the basepoint stay the same.

## Main results

* `FloerAnalysis.GenericCurves.exists_diffeomorph_complexStructurePath_mem`: the data.
-/

open HeegaardFloer Metric Set
open Complex.HadamardThreeLines (verticalStrip)
open SymmetricProductSpace
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- Moving the circles of two families by a map that fixes their crossings leaves the common
points of their tori where they are. -/
private theorem mem_torus_of_forall_crossings {S : Type*} [TopologicalSpace S] {d : ℕ}
    {a b : Fin d → Circle → S} {f : S → S} (hf : Function.Injective f)
    (hfix : ∀ q ∈ crossings a b, f q = q) {s : SymmetricProductSpace S d}
    (hs : s ∈ torus (range ∘ fun i => f ∘ a i) ∩ torus (range ∘ fun i => f ∘ b i)) :
    s ∈ torus (range ∘ a) ∩ torus (range ∘ b) := by
  have key : ∀ q ∈ points s, ∀ t : S, f t = q → t = q := fun q hq t ht => by
    obtain ⟨i, u, hu⟩ := BP.mem_iUnion_of_mem_points hs.1 hq
    obtain ⟨j, v, hv⟩ := BP.mem_iUnion_of_mem_points hs.2 hq
    have h1 : a i u = t := hf (hu.trans ht.symm)
    have h2 : b j v = t := hf (hv.trans ht.symm)
    exact (hfix t ⟨mem_iUnion.2 ⟨i, u, h1⟩, mem_iUnion.2 ⟨j, v, h2⟩⟩).symm.trans ht
  have hmem : ∀ {c : Fin d → Circle → S}, s ∈ torus (range ∘ fun i => f ∘ c i) →
      s ∈ torus (range ∘ c) := fun {c} h => by
    obtain ⟨q, hq, rfl⟩ := h
    refine ⟨q, fun k => ?_, rfl⟩
    obtain ⟨t, ht⟩ := hq k
    exact ⟨t, key _ (mem_points_mk.2 ⟨k, rfl⟩) _ ht⟩
  exact ⟨hmem hs.1, hmem hs.2⟩

/-- **Analytic data with a generic complex structure.**  The surface of a diagram of positive genus
has another complex structure, with analytic data for the same handlebodies, circles and basepoint,
for which the constant path at the complex structure is generic, the discs of index one have clean
curves, and the others are limits of discs with clean curves. -/
theorem exists_diffeomorph_complexStructurePath_mem {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (E : AnalyticDiagram o) (hE : 0 < E.genus) :
    ∃ (F : AnalyticDiagram o) (f : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ F.Surface),
      (F.genus = E.genus ∧ F.lowerBody = E.lowerBody ∧ F.upperBody = E.upperBody ∧
        (∀ x, F.inclusion (f x) = E.inclusion x) ∧ IsOrientationPreservingOn f univ ∧
        range (fun i => range (f ∘ E.lower i)) = range (range ∘ F.lower) ∧
        range (fun i => range (f ∘ E.upper i)) = range (range ∘ F.upper) ∧
        f E.basepoint = F.basepoint) ∧
      (E.IsAdmissible → F.IsAdmissible) ∧
      (∀ φ s, E.IsAdmissibleFor φ s → F.IsAdmissibleFor φ s) ∧
      complexStructurePath F.SymProduct ∈ GenericPaths F ∧
      ∀ (x y : F.SymProduct) (u : holomorphicDiscs F.lower F.upper x y),
        (HasMaslovIndex SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.upper) x y u.1 1 →
          ∀ ζ ∈ verticalStrip 0 1,
            IsCleanAt F.basepoint (fun ζ => stripForm u.1 (ζ.re, ζ.im)) ζ) ∧
        u ∈ closure {v | ∀ ζ ∈ verticalStrip 0 1,
          IsCleanAt F.basepoint (fun ζ => stripForm v.1 (ζ.re, ζ.im)) ζ} := by
  have hd : 0 < E.genus + 1 - 1 := by omega
  let D := AnalyticBridge.pointed E hd
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h3 : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨f, hf, hcr, hw, hdisc⟩ := exists_pushforward_isRegularDisc D rfl h3 ENNReal.ofNat_ne_top
  obtain ⟨A, -⟩ := D.exists_pushforward_data f hf (AnalyticBridge.data E hd)
  have hι : ∀ x, (E.inclusion ∘ f.symm) (f x) = E.inclusion x := fun x =>
    congrArg E.inclusion (f.symm_apply_apply x)
  have key (P : (Fin (E.genus + 1 - 1) → Circle → Y) → (Fin (E.genus + 1 - 1) → Circle → Y) →
      Y → Prop) (h : P (fun i => E.inclusion ∘ E.lower i) (fun i => E.inclusion ∘ E.upper i)
        (E.inclusion E.basepoint)) :
      P (fun i => (E.inclusion ∘ f.symm) ∘ f ∘ E.lower i)
        (fun i => (E.inclusion ∘ f.symm) ∘ f ∘ E.upper i)
        ((E.inclusion ∘ f.symm) (f E.basepoint)) := by
    convert h using 1
    · exact funext fun i => funext fun u => hι _
    · exact funext fun i => funext fun u => hι _
    · exact hι _
  have hdiag := key (fun a b z => IsComplexHeegaardDiagram o E.genus 1 E.lowerBody E.upperBody a b
    (fun _ => z) (E.inclusion ∘ f.symm))
      { isPointed := E.isDiagram.isPointed
        complexStructure :=
          FloerTheory.GradingDefect.isSurfaceComplexStructure_comp_diffeomorph f.symm
            (BP.det_mfderiv_symm_pos f fun x => hf x (mem_univ x)) E.isDiagram.complexStructure
        lower_isSmoothEmbedding := E.isDiagram.lower_isSmoothEmbedding
        upper_isSmoothEmbedding := E.isDiagram.upper_isSmoothEmbedding
        exists_crossing := E.isDiagram.exists_crossing }
  let F : AnalyticDiagram o :=
    { genus := E.genus
      lowerBody := E.lowerBody
      upperBody := E.upperBody
      Surface := E.Surface
      inclusion := E.inclusion ∘ f.symm
      lower := fun i => f ∘ E.lower i
      upper := fun i => f ∘ E.upper i
      basepoint := f E.basepoint
      isDiagram := hdiag
      sphere_eq_const := fun u v hu hv huv h0 => E.sphere_eq_const u v hu hv huv
        (mem_torus_of_forall_crossings f.injective hcr h0)
      marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      exists_isNearlySymmetric := A.exists_isNearlySymmetric
      meetsEveryRegion := A.meetsEveryRegion
      basepoint_mem_marked := A.w_mem 0
      disjoint_closure := A.disjoint_closure }
  obtain ⟨U, hU⟩ := FloerTheory.GenericPaths.exists_isNeighbourhoodFor F
  have hpath := (AnalyticBridge.data F hd).isPath_complexStructurePath
  refine ⟨F, f, ⟨rfl, rfl, rfl, hι, hf, rfl, rfl, rfl⟩,
    key fun a b z => Manifold3.IsAdmissibleDiagram _ a b {z}, fun φ s h =>
      ⟨fun hφ => key (fun a b z => IsStronglyAdmissible o _ _ a b z s) (h.1 hφ),
        fun hφ => key (fun a b z => IsWeaklyAdmissible o _ _ a b z s) (h.2 hφ)⟩,
    ⟨hpath, ⟨U, hU, fun r _ => hU.2.1⟩, ?_⟩, fun x y u => ?_⟩
  · exact FloerTheory.GenusOneExample.isTransverse_of_smoothDiscs (D := AnalyticBridge.pointed F hd)
      (A := AnalyticBridge.data F hd) (TR.hasSmoothDiscs _) h3 ENNReal.ofNat_ne_top ⟨_, hpath⟩
      fun x y u hu => (hdisc x.1 y.1 ⟨u, hu⟩).1
  · have h1 := (hdisc x y u).2 0
    rwa [← hw 0] at h1

end FloerAnalysis.GenericCurves
