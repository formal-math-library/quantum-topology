/-
Domains of discs in the symmetric product of an open piece of a surface.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenPiece
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.WindingMap
import Canon.Lemmas.Sutured.CappedDiagram.Counts

/-!
# Domains in an open piece

A disc in the tuples of points of an open piece has, at the points of the piece, the same domain
in the whole surface as in the piece.

## Main results

* `FarFloer.Sutured.domain_piecePoints`: the domain on the piece.
-/

open Set Filter Metric TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis SymmetricProductSpace

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {U : Opens S} [hU : Nonempty U] {d : ℕ} {a b : Fin d → Circle → S} {haU : ∀ k z, a k z ∈ U}
  {hbU : ∀ k z, b k z ∈ U}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] hU in
/-- A point of the piece lies off the curves there exactly when it does in the surface. -/
theorem mem_offCurves_pieceCurves_iff {q : U} :
    q ∈ offCurves (range ∘ pieceCurves haU) (range ∘ pieceCurves hbU) ↔
      (q : S) ∈ offCurves (range ∘ a) (range ∘ b) := by
  have key : ∀ {c : Fin d → Circle → S} (hc : ∀ k z, c k z ∈ U) (k : Fin d),
      q ∈ range (pieceCurves hc k) ↔ (q : S) ∈ range (c k) := fun hc k =>
    ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, Function.comp_apply,
    key]

variable {x₀ y₀ : SymmetricProductSpace U d} {x y : SymmetricProductSpace S d}
  {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace U d)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  (hu₀ : IsWhitneyDisk (torus (range ∘ pieceCurves haU)) (torus (range ∘ pieceCurves hbU))
    x₀ y₀ u₀)
  (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
  (huu : ∀ z, u z = piecePoints U d (u₀ z)) {g : S → ℤ}
  (hg : IsDomain (range ∘ a) (range ∘ b) (Quot.mk _ ⟨u, hu⟩) g)

include hu₀ huu hg

/-- **On the piece the domain is that in the piece.** -/
theorem domain_piecePoints {f : U → ℤ}
    (hf : IsDomain (range ∘ pieceCurves haU) (range ∘ pieceCurves hbU) (Quot.mk _ ⟨u₀, hu₀⟩) f)
    {q : U} (hq : q ∈ offCurves (range ∘ pieceCurves haU) (range ∘ pieceCurves hbU)) :
    g q = f q := by
  classical
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves hq
  obtain ⟨hqa', hqb'⟩ := notMem_of_mem_offCurves (mem_offCurves_pieceCurves_iff.1 hq)
  let F : C(SymmetricProductSpace U d, SymmetricProductSpace S d) :=
    ⟨SymmetricProductSpace.map Subtype.val,
      (continuousOn_map isOpen_univ continuous_subtype_val.continuousOn).comp_continuous
        continuous_id fun _ _ _ => mem_univ _⟩
  have hFu : F.comp u₀ = u := ContinuousMap.ext fun z => (huu z).symm
  have hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → q ∉ points (u₀ z) := fun z hz hm => by
    rcases le_total 0 (z : ℂ).re with hre | hre
    · obtain ⟨P, hP, he⟩ := hu₀.2.2.1 z hz hre
      obtain ⟨k, hk⟩ := mem_points_mk.1 (he.symm ▸ hm)
      exact hqa k (hk ▸ hP k)
    · obtain ⟨P, hP, he⟩ := hu₀.2.2.2 z hz hre
      obtain ⟨k, hk⟩ := mem_points_mk.1 (he.symm ▸ hm)
      exact hqb k (hk ▸ hP k)
  have hn := hasWindingAt_of_isDomain hu₀ hf hqa hqb
  have hn' := Stab.hasWindingAt_comp (f := (Subtype.val : U → S)) (F := F) (R := 0)
    (q := q) (q' := (q : S)) (fun s => by rw [zero_add]; exact points_map _ s)
    (Multiset.notMem_zero _) (fun a => ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩)
    continuous_subtype_val.continuousAt
    (Eventually.of_forall fun a => by simp [Opens.chartAt_eq]) hbd hn
  rw [hFu] at hn'
  exact (hasWindingAt_of_isDomain hu hg hqa' hqb').unique hn'

end FarFloer.Sutured
