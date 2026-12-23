import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lemmas.FurtherTheory.HandleCycles.Pattern
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.Wajnryb.Proofs.Twists.Inverse

/-!
# Two systems of cycles of the handles

An orientation-preserving homeomorphism of a closed oriented surface carries one system of cycles
of the handles to the other.  So the twists about the two systems are conjugate by one mapping
class.

## Main results

* `FurtherTheory.IsHandleCycles.exists_homeomorphPreserves`: the homeomorphism.
* `FurtherTheory.IsHandleCycles.exists_twists_conj`: the mapping class.
-/

open Set Surface
open scoped Manifold ContDiff

namespace FurtherTheory.IsHandleCycles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {n : ℕ} {U U' : Set S} {a b d e a' b' d' e' : Fin (n + 1) → Set S}

/-- The cycles are preimages of the standard curves under a homeomorphism that preserves the
orientation. -/
theorem exists_homeomorphPreserves_standard (h : IsHandleCycles U a b d e)
    (o : Manifold.Orientation (𝓡 2) S) :
    ∃ F : S ≃ₜ standard (n + 1), o.HomeomorphPreserves (standardOrientation (n + 1)) F ∧
      ∀ k, a k = F ⁻¹' (if (k : ℕ) = 0 then HandleCycles.across _ k 1 else HandleCycles.gap _ k) ∧
        b k = F ⁻¹' HandleCycles.rim _ k ∧ d k = F ⁻¹' HandleCycles.across _ k 1 ∧
        e k = F ⁻¹' HandleCycles.across _ k (if (k : ℕ) = 0 then 1 else -1) := by
  have := h.isHandleCurves.isOfType.connectedSpace
  obtain ⟨F, -, hF⟩ := h.exists_homeomorph
  rcases o.homeomorphPreserves_or_neg (standardOrientation (n + 1)) F with hp | hp
  · exact ⟨F, hp, fun k => ⟨(hF k).2.2.2, (hF k).1, (hF k).2.1, (hF k).2.2.1⟩⟩
  have hm : (-standardOrientation (n + 1)).HomeomorphPreserves (standardOrientation (n + 1))
      (standardMirror (n + 1)) := Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => (contMDiff_standardMirror _).mdifferentiable (by simp) x) fun x _ =>
      Manifold.Orientation.preservesAt_neg_left_iff.2 (reverses_standardMirror _ x)
  refine ⟨F.trans (standardMirror (n + 1)), hp.trans_of_isInteriorPoint hm fun x _ =>
    BoundarylessManifold.isInteriorPoint, fun k => ?_⟩
  have hr (p : standard (n + 1)) : standardMirror (n + 1) p ∈ HandleCycles.rim _ k ↔
      p ∈ HandleCycles.rim _ k := by
    simp [HandleCycles.rim, standardMirror_val]
  have hx (s : ℝ) (p : standard (n + 1)) : standardMirror (n + 1) p ∈ HandleCycles.across _ k s ↔
      p ∈ HandleCycles.across _ k s := by
    simp [HandleCycles.across, standardMirror_val]
  have hg (p : standard (n + 1)) : standardMirror (n + 1) p ∈ HandleCycles.gap _ k ↔
      p ∈ HandleCycles.gap _ k := by
    simp [HandleCycles.gap, standardMirror_val]
  refine ⟨(hF k).2.2.2.trans (ext fun p => ?_), (hF k).1.trans (ext fun p => (hr _).symm),
    (hF k).2.1.trans (ext fun p => (hx _ _).symm), (hF k).2.2.1.trans (ext fun p => (hx _ _).symm)⟩
  split_ifs
  exacts [(hx _ _).symm, (hg _).symm]

/-- An orientation-preserving homeomorphism carries one system of cycles of the handles to the
other. -/
theorem exists_homeomorphPreserves (h : IsHandleCycles U a b d e)
    (h' : IsHandleCycles U' a' b' d' e') (o : Manifold.Orientation (𝓡 2) S) :
    ∃ f : S ≃ₜ S, o.HomeomorphPreserves o f ∧
      ∀ k, f '' a k = a' k ∧ f '' b k = b' k ∧ f '' d k = d' k ∧ f '' e k = e' k := by
  obtain ⟨F, hF, hk⟩ := h.exists_homeomorphPreserves_standard o
  obtain ⟨F', hF', hk'⟩ := h'.exists_homeomorphPreserves_standard o
  have hi (X : Set (standard (n + 1))) : F.trans F'.symm '' (F ⁻¹' X) = F' ⁻¹' X := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext p
    simp
  refine ⟨F.trans F'.symm, hF.trans_of_isInteriorPoint (hF'.symm_of_isInteriorPoint fun _ _ =>
    BoundarylessManifold.isInteriorPoint) fun _ _ => BoundarylessManifold.isInteriorPoint,
    fun k => ?_⟩
  obtain ⟨ha, hb, hd, he⟩ := hk k
  obtain ⟨ha', hb', hd', he'⟩ := hk' k
  exact ⟨by rw [ha, ha', hi], by rw [hb, hb', hi], by rw [hd, hd', hi], by rw [he, he', hi]⟩

/-- **The twists about two systems of cycles of the handles** are conjugate by one mapping
class. -/
theorem exists_twists_conj [T2Space S] (h : IsHandleCycles U a b d e)
    (h' : IsHandleCycles U' a' b' d' e') (o : Manifold.Orientation (𝓡 2) S) :
    ∃ m : Mod o (∅ : Set S), ∀ k (t t' : Mod o (∅ : Set S)),
      (IsDehnTwist o ∅ (a k) t → IsDehnTwist o ∅ (a' k) t' → t' = m * t * m⁻¹) ∧
      (IsDehnTwist o ∅ (b k) t → IsDehnTwist o ∅ (b' k) t' → t' = m * t * m⁻¹) ∧
      (IsDehnTwist o ∅ (d k) t → IsDehnTwist o ∅ (d' k) t' → t' = m * t * m⁻¹) ∧
      (IsDehnTwist o ∅ (e k) t → IsDehnTwist o ∅ (e' k) t' → t' = m * t * m⁻¹) := by
  have hS : IsOfType S (n + 1) 0 0 := h.isHandleCurves.isOfType
  have := hS.compactSpace
  obtain ⟨f, hf, hk⟩ := h.exists_homeomorphPreserves h' o
  let u : homeoGroup o (∅ : Set S) := ⟨f, mem_homeoGroup_empty hf⟩
  have hb := ClosedOriented.bijective_toHomeoMod ⟨o, hS⟩ n.succ_pos
  obtain ⟨m, hm⟩ := hb.2 (QuotientGroup.mk u)
  have key {c c' : Set S} (hc : f '' c = c') {t t' : Mod o (∅ : Set S)} (ht : IsDehnTwist o ∅ c t)
      (ht' : IsDehnTwist o ∅ c' t') : t' = m * t * m⁻¹ := by
    have h1 := ht.isLeftDehnTwist.conj u
    rw [← hm, ← map_inv, ← map_mul, ← map_mul] at h1
    subst hc
    have h2 := hb.1 (IsLeftDehnTwist.eq (Sg := ⟨o, hS⟩) ht'.isLeftDehnTwist h1)
    rw [← inv_inj, h2]
    group
  exact ⟨m, fun k t t' => ⟨key (hk k).1, key (hk k).2.1, key (hk k).2.2.1, key (hk k).2.2.2⟩⟩

end FurtherTheory.IsHandleCycles
