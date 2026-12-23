/-
The signed hat groups of lens spaces are free.
-/
import Canon.FloerAnalysis.MovesConnectDiagrams.Proofs
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.LensDiagram
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.LevelRank
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Moves

/-!
# The signed hat groups of lens spaces

Every diagram with one basepoint of a manifold homeomorphic to `L(p, q)` is joined by moves to the
diagram of genus one, whose signed complexes have no differential.  Moves keep free levels, so at
generic paths the signed hat complex of every system of the diagram has the homology `ℤ^p`.

## Main results

* `FarFloer.LensSpace.holdsForGenericPath_hatGroup_lensSpace`: the groups.
-/

open Set Relation HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

/-- A diagram with one basepoint of a rational homology sphere is rigid without further points. -/
theorem isRigid_empty_of_isRationalHomologySphere {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    {D : PointedDiagram} (h : D.IsDiagramOf o) (hk : D.k = 1) :
    IsRigid D (∅ : Finset D.Surface) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  exact ⟨fun _ _ => Finset.sum_empty, fun _ hP _ =>
    h.eq_zero_of_forall_isNull hk (Diag.isNull_of_isRationalHomologySphere hM) hP⟩

/-- **The signed hat groups of a lens space are free of rank `p`**: for all data of a diagram with
one basepoint and at generic paths, every system of orientations has them. -/
theorem holdsForGenericPath_hatGroup_lensSpace
    (hends : HasSignedEnds) (hhat : Based.HasHatSignedEnds)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ} [NeZero p] {q : ℤ}
    (hq : IsCoprime (p : ℤ) q) (e : Manifold3.LensSpace p q ≃ₜ M)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) {o : Manifold.Orientation (𝓡 3) M}
    {D : PointedDiagram} (hk : D.k = 1) (hD : D.IsDiagramOf o) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J =>
      ∀ or : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        Nonempty (lineGroup D ∅ or J (fun _ => 0) 0 ≃+ (Fin p → ℤ)) := by
  obtain ⟨D₀, hk₀, hD₀, hA₀, hcard, hnone⟩ :=
    exists_diagram_forall_not_isBlockedClass hq e hM o
  have hfree : HasFreeLevels ⟨D₀, ∅⟩ p := hasFreeLevels_of_forall_not_isBlockedClass hnone hcard
  have hkeep : IsKeptByRigidMoves fun P r => ¬ HasFreeLevels P r :=
    isKeptByRigidMoves_of_sameLineGroups
      (fun _ _ _ h hQ hP => hQ (hP.of_hasSameLineGroups h)) hends hhat
  have hjoined : ReflTransGen MoveStep ⟨D₀, ((∅ : Finset D₀.Surface) : Set D₀.Surface)⟩ ⟨D, ∅⟩ := by
    rw [Finset.coe_empty]
    exact moves_of_areJoined ((moves_connect_pointed_diagrams_proved o).2.2 D₀ D hk₀ hk hD₀ hD hA₀
      (hD.isAdmissible_of_isRationalHomologySphere hk hM))
  obtain ⟨z, hz, -, hiff⟩ :=
    exists_rigid_of_moves hkeep (isRigid_empty_of_isRationalHomologySphere hM hD₀ hk₀) hjoined
  obtain rfl : z = ∅ := Finset.coe_injective (hz.trans Finset.coe_empty.symm)
  obtain ⟨t, ht, hd, hgen⟩ := not_not.1 (fun hn => (hiff p).2 hn hfree) A
  refine ⟨t, ht, hd, fun J hJ or => ?_⟩
  obtain ⟨m, hm, hgroup⟩ := hgen J hJ or (fun _ => 0) fun _ _ _ _ _ _ _ => by simp
  have hm0 : ∀ b, b ≠ 0 → m b = 0 := fun b hb => by
    by_contra hne
    have : IsEmpty ↥{x : D.Generator | (0 : ℤ) = b} := ⟨fun x => hb x.2.symm⟩
    have := Nat.pos_of_ne_zero hne
    have : Nontrivial (Fin (m b) → ℤ) := ⟨⟨0, 1, fun h => zero_ne_one (congrFun h ⟨0, this⟩)⟩⟩
    have : Subsingleton (lineGroup D ∅ or J.1 (fun _ => 0) b) :=
      (Submodule.Quotient.mk_surjective _).subsingleton
    exact not_subsingleton (Fin (m b) → ℤ) (hgroup b).some.symm.toEquiv.subsingleton
  have : (m.sum fun _ n => n) = m 0 :=
    Finset.sum_eq_single 0 (fun b _ hb => hm0 b hb) fun h => Finsupp.notMem_support_iff.1 h
  rw [hm] at this
  exact this ▸ hgroup 0

end FarFloer.LensSpace

end
