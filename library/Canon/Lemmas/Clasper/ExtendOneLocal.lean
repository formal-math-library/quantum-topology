/-
Extending a circle-valued function by the constant `1` from the image of a locally injective
chart of a 3-manifold.
-/
import Canon.Lemmas.Clasper.ExtendOne

/-!
# Extension by `1` through a locally injective chart

The extension of a circle-valued function by `1` through an injective chart
(`Clasper.exists_extend_one`) also works for a chart which is only locally injective, as long as
the function takes the same value at points with the same image: the charts of a tubular
neighbourhood of a torus in the 3-torus, read in the universal cover, are of this kind.  The
function has to be `1` at the points whose image is not in the image of a compact set.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Extension by `1` through a locally injective chart.**  Let `χ` be a continuous, locally
injective map of the open set `D` of `ℝ × ℂ` into a Hausdorff 3-manifold and `f` a circle-valued
function on `D`, continuous off the set `Z`, which takes the same value at any two points of `D`
with the same image and is `1` at the points whose image does not lie in the image of the
compact subset `K` of `D`.  Then there is a function `Φ` on the manifold with `Φ (χ p) = f p`
on `D`, equal to `1` outside `χ '' K`, and continuous off `χ '' (D ∩ Z)`. -/
theorem exists_extend_one_of_locally_injOn {D K Z : Set (ℝ × ℂ)} (hD : IsOpen D)
    (hK : IsCompact K) (hKD : K ⊆ D) {χ : ℝ × ℂ → M} (hχ : ContinuousOn χ D)
    (hloc : ∀ p ∈ D, ∃ U ∈ nhds p, Set.InjOn χ U) {f : ℝ × ℂ → Circle}
    (hf : ContinuousOn f (D \ Z)) (hcomp : ∀ p ∈ D, ∀ p' ∈ D, χ p = χ p' → f p = f p')
    (hf1 : ∀ p ∈ D, χ p ∉ χ '' K → f p = 1) :
    ∃ Φ : M → Circle, ContinuousOn Φ (χ '' (D ∩ Z))ᶜ ∧ (∀ p ∈ D, Φ (χ p) = f p) ∧
      ∀ y, y ∉ χ '' K → Φ y = 1 := by
  classical
  -- the extension: the value of `f` at a point of `D` over `y`, and `1` off the image of `D`
  let Φ : M → Circle := fun y => if h : ∃ p ∈ D, χ p = y then f h.choose else 1
  have hΦ : ∀ p ∈ D, Φ (χ p) = f p := by
    intro p hp
    have h : ∃ q ∈ D, χ q = χ p := ⟨p, hp, rfl⟩
    change (if h : ∃ q ∈ D, χ q = χ p then f h.choose else 1) = f p
    rw [dif_pos h]
    exact hcomp _ h.choose_spec.1 p hp h.choose_spec.2
  have hΦ1 : ∀ y, y ∉ χ '' K → Φ y = 1 := by
    intro y hy
    by_cases h : ∃ p ∈ D, χ p = y
    · obtain ⟨p, hp, rfl⟩ := h
      exact (hΦ p hp).trans (hf1 p hp hy)
    · exact dif_neg h
  refine ⟨Φ, ?_, hΦ, hΦ1⟩
  intro y hy
  by_cases hyK : y ∈ χ '' K
  · -- near a point of the image of `K` the extension is `f` read through a local embedding
    obtain ⟨p, hpK, rfl⟩ := hyK
    have hpD : p ∈ D := hKD hpK
    have hpZ : p ∉ Z := fun hpZ => hy ⟨p, ⟨hpD, hpZ⟩, rfl⟩
    obtain ⟨U, hU, hinj⟩ := hloc p hpD
    have hVD : interior U ∩ D ⊆ D := Set.inter_subset_right
    have hV : IsOpen (interior U ∩ D) := isOpen_interior.inter hD
    have hemb := isOpenEmbedding_domRestrict_of_injOn hV (hχ.mono hVD)
      (hinj.mono (Set.inter_subset_left.trans interior_subset))
    let p' : ↥(interior U ∩ D) := ⟨p, mem_interior_iff_mem_nhds.2 hU, hpD⟩
    have hpre : (interior U ∩ D).domRestrict χ ⁻¹' (χ '' (D ∩ Z))ᶜ ⊆
        {q : ↥(interior U ∩ D) | (q : ℝ × ℂ) ∉ Z} :=
      fun q hq hqZ => hq ⟨q, ⟨hVD q.2, hqZ⟩, rfl⟩
    have hval : Filter.Tendsto (fun q : ↥(interior U ∩ D) => (q : ℝ × ℂ))
        (nhdsWithin p' {q : ↥(interior U ∩ D) | (q : ℝ × ℂ) ∉ Z}) (nhdsWithin p (D \ Z)) :=
      continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin fun q hq => ⟨hVD q.2, hq⟩
    have hfp : Filter.Tendsto (fun q : ↥(interior U ∩ D) => f q)
        (nhdsWithin p' {q : ↥(interior U ∩ D) | (q : ℝ × ℂ) ∉ Z}) (nhds (f p)) :=
      (hf p ⟨hpD, hpZ⟩).tendsto.comp hval
    change Filter.Tendsto Φ (nhdsWithin ((interior U ∩ D).domRestrict χ p') (χ '' (D ∩ Z))ᶜ)
      (nhds (Φ (χ p)))
    rw [← hemb.map_nhdsWithin_preimage_eq, Filter.tendsto_map'_iff, hΦ p hpD]
    exact (hfp.mono_left (nhdsWithin_mono _ hpre)).congr fun q => (hΦ q (hVD q.2)).symm
  · -- off the image of `K` the extension is `1` near `y`, the image of `K` being closed
    have hclosed : IsClosed (χ '' K) := (hK.image_of_continuousOn (hχ.mono hKD)).isClosed
    have hev : Φ =ᶠ[nhds y] fun _ => 1 :=
      Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hyK) fun z hz => hΦ1 z hz
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

end Clasper
