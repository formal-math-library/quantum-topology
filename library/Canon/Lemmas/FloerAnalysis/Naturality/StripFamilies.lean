/-
The ends of the families of nearly symmetric structures over the strip.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Canon.Lemmas.Supplements.StructureJoinings.Joined

/-!
# The ends of a strip family

Two paths in a connected open set `U` of nearly symmetric structures are the ends of a family over
the strip with values in `U`, and the ends of such a family are paths in `U`.

## Main results

* `FloerAnalysis.exists_isStripFamily_iff`: the paths that are the ends of a family.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.NearlySymmetricContractible Supplements.StructureJoinings

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- A path that agrees on the unit interval with the members of a strip family at one time is a
path of nearly symmetric structures. -/
theorem IsStripFamily.mem_nearlySymmetricPaths {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : IsStripFamily a b B V g U J J' T K) (t : ℝ)
    {L : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, K s t = L s) :
    L ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g U := by
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := hL s hs ▸ h.2 s hs t
  refine ⟨⟨⟨fun s hs => hL s hs ▸ h.1.1 s hs t, ?_⟩, fun s hs => ?_, fun s hs => ?_⟩,
    fun s hs => (h1 s hs).1.2⟩
  · refine (h.1.2.comp (f := fun p : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace S d) => ((p.1, t), p.2))
      ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd).contMDiffOn
      fun p hp => ⟨⟨hp.1, mem_univ _⟩, mem_univ _⟩).congr fun p hp => ?_
    simp only [Function.comp_apply, hL p.1 hp.1]
  · exact (h1 s hs).1.1.2.2.1 0 ⟨le_rfl, zero_le_one⟩
  · exact (h1 s hs).1.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩

/-- **Strip families join any two paths.**  Two paths are the ends of a family with values in a
connected open set of nearly symmetric structures exactly when they are paths of structures that
lie in this set. -/
theorem exists_isStripFamily_iff (hD : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    {W : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))} (hW : IsOpen W)
    (hc : IsPreconnected (structures V g ∩ W)) :
    (∃ T K, IsStripFamily a b B V g W J J' T K) ↔
      J ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g W ∧
        J' ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g W := by
  refine ⟨fun ⟨T, K, h⟩ => ⟨h.mem_nearlySymmetricPaths (-T - 1) fun s hs =>
    (h.2 s hs _).2.1 (by linarith), h.mem_nearlySymmetricPaths (T + 1) fun s hs =>
      (h.2 s hs _).2.2 (by linarith)⟩, fun ⟨h, h'⟩ => ?_⟩
  have hmem {L : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
      (hL : L ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g W) :
      L ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g (structures V g ∩ W) :=
    ⟨hL.1, fun s hs => ⟨isNearlySymmetricPathFor_const hL.1 hs, hL.2 s hs⟩⟩
  obtain ⟨T, K, -, hK, hKW⟩ :=
    isJoinedIn_of_isPreconnected hD.2.2.2.1 hD.2.2.2.2.2.2 hW hc (hmem h) (hmem h')
  exact ⟨T, fun s t => K t s, hK.isAlmostComplexFamily, fun s hs t =>
    ⟨⟨⟨hD, ((hKW t).2 s hs).1⟩, ((hKW t).2 s hs).2⟩, fun ht => congrFun (hK.eq_bot t ht.le) s,
      fun ht => congrFun (hK.eq_top t ht.le) s⟩⟩

end FloerAnalysis
