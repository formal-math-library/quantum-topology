/-
The diagram of genus one of a lens space without classes of the hat complex.
-/
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.TopLine
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.HAT.CodeCount
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CodeDiagram
import Canon.Lemmas.HeegaardFloer.LensTorusSquares

/-!
# The diagram of genus one of a lens space

The torus diagram of `L(p, q)` has `p` generators.  No domain off the basepoint joins two of them,
as a code, and none but zero joins one to itself, as the first homology is finite.  So no class of
index one avoids the basepoint, whatever the counts: every signed hat differential is zero.

## Main results

* `FarFloer.LensSpace.exists_diagram_forall_not_isBlockedClass`: the diagram.
-/

open Set Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

/-- **The diagram of genus one of a lens space**: `p` generators and no class of index one off the
basepoint. -/
theorem exists_diagram_forall_not_isBlockedClass {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {p : ℕ} [NeZero p] {q : ℤ} (hq : IsCoprime (p : ℤ) q)
    (e : Manifold3.LensSpace p q ≃ₜ M) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ D : PointedDiagram, D.k = 1 ∧ D.IsDiagramOf o ∧ D.IsAdmissible ∧
      Nat.card D.Generator = p ∧
      ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y), ¬ Signs.IsBlockedClass D ∅ x y φ := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have := LensTorus.t2Space_lensSpace (p := p) (q := q)
  obtain ⟨u, v, huv⟩ := id hq
  obtain ⟨α, hα⟩ := crossingIndex_surjective ((-v : ℤ) : ZMod p)
  have hvq : ((v : ℤ) : ZMod p) * (q : ZMod p) = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) huv
    push_cast at h
    rwa [ZMod.natCast_self, mul_zero, zero_add] at h
  have hα' : crossingIndex α * (q : ZMod p) = -1 := by
    rw [hα]; push_cast; rw [neg_mul, hvq]
  have hunit : IsUnit (crossingIndex α) :=
    .of_mul_eq_one (-(q : ZMod p)) (by rw [mul_neg, hα', neg_neg])
  have hdiag := (LensTorus.isHeegaardDiagram (p := p) (q := q) ⟨u, v, huv⟩).image e
  have hcode := (LensTorus.isCellCode (p := p) (q := q) ⟨u, v, huv⟩ hα').image e.isEmbedding
  rw [Set.image_inter e.injective] at hcode
  obtain ⟨D, hd, w, hk, hDo, hA, hw, hc⟩ := Surgery.exists_pointedDiagram_of_isCellCode o hdiag
    hcode (isAdmissibleCode_squareBase hunit) one_pos
  refine ⟨D, hk, hDo, hA, ?_⟩
  have : Subsingleton (Fin D.d) := hd ▸ inferInstance
  set circ : Fin p × Bool → Fin D.d := Fin.cast hd ∘ fun _ => 0
  have hgen : ∀ x, IsGenerator circ x ↔ ∃ a, x = {a} := fun x => by
    rw [← Finset.card_eq_one]
    have hall : ∀ s i, (x.filter fun a => circ (a, s) = i) = x := fun s i =>
      Finset.filter_true_of_mem fun a _ => Subsingleton.elim _ _
    exact ⟨fun h => hall false (circ (α, false)) ▸ h false (circ (α, false)),
      fun h s i => by rw [hall, h]⟩
  obtain ⟨edge', B', σ, hread, hone⟩ : ∃ (edge' : Fin p × ZMod 4 → Fin p × ZMod 4)
      (B' : Finset (Fin p × ZMod 4)) (σ : Fin p × ZMod 4 ≃ (Cells.cellPair D).Dart),
      CodeCells.IsReading (Cells.cellPair D) w edge' circ B' σ ∧
      ∀ F a b, HeegaardFloer.IsDomain edge' B' F {a} {b} → a = b := by
    rcases CodeCells.exists_isReading (Cells.cellPair D) hc with ⟨σ, h⟩ | ⟨σ, h⟩
    · exact ⟨_, _, σ, h, fun F a b hF => eq_of_isDomain_singleton hF⟩
    · refine ⟨_, _, σ, h, fun F a b hF =>
        (eq_of_isDomain_singleton (α := α) (φ := F ∘ mirrorCorner) ?_).symm⟩
      have := hF.mirror (mirrorEdge_involutive lensEdge_lensEdge)
      rwa [mirrorEdge_mirrorEdge, mirrorBase_mirrorBase] at this
  obtain ⟨g, hg⟩ := CodeCells.exists_generators hread
  refine ⟨?_, fun x y φ hφ => ?_⟩
  · rw [← Nat.card_congr g]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun a : Fin p => (⟨{a}, (hgen _).2 ⟨a, rfl⟩⟩ : {x // IsGenerator circ x}))
      ⟨fun a b h => Finset.singleton_injective (congrArg Subtype.val h), fun x => ?_⟩)).symm.trans
        (Nat.card_fin p)
    obtain ⟨a, ha⟩ := (hgen x.1).1 x.2
    exact ⟨a, Subtype.ext ha.symm⟩
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  obtain rfl := hφ.1 μ hμ
  obtain ⟨⟨x, hx⟩, rfl⟩ := g.surjective x
  obtain ⟨⟨y, hy⟩, rfl⟩ := g.surjective y
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hfw : ∀ i, f (D.w i) = 0 := (hf.isWFree_iff fun i => D.w_notMem i).1 hφ.2.1
  have hF := CodeCells.isDomain_code hread hg hf
    (by simpa [hw] using hfw (Fin.cast hk.symm 0))
  obtain ⟨a, rfl⟩ := (hgen x).1 hx
  obtain ⟨b, rfl⟩ := (hgen y).1 hy
  obtain rfl := hone _ a b hF
  have hzero : EqOn f (fun _ => (0 : ℤ)) (offCurves (range ∘ D.lower) (range ∘ D.upper)) :=
    fun r hr => hDo.eq_zero_of_forall_isNull hk (Diag.isNull_of_isRationalHomologySphere hM)
      (hf.isPeriodicDomain
        (fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed)
        (fun k => (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed)
        (by rintro _ ⟨i, rfl⟩; exact hfw i)) r hr
  have h := D.maslovIndex_eq_measures _ _ hμ hf
  rw [eulerMeasure_congr hzero, pointMeasure_congr hzero] at h
  have hpoint : pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) (fun _ => (0 : ℤ)) =
      fun _ => 0 := funext fun r => by simp [pointMeasureAt]
  simp [eulerMeasure, regionValue, pointMeasure, hpoint] at h

end FarFloer.LensSpace

end
