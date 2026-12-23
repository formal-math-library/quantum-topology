/-
The graded classes of the vertices of the cube of a code that carries the resolutions.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.HatBridge
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CoverCode
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeGrading
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.PeriodicDomainRank
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.UnlinkTorsion

/-!
# The degrees of a vertex of the cube

At a state whose resolution is a trivial link of `r + 1` components the code of the vertex is a
nice admissible code of a connected sum of `r` copies of `S² × S¹`.  Its graded class gives the
vertex of the cube of the whole code torsion generators with relative degrees, whose homology has
binomial dimensions degree by degree.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Proposition 6.1.

## Main results

* `FloerAnalysis.BDC.exists_degreePart_of_classesIn`: degrees of a code on its matrix of counts.
* `FloerAnalysis.BDC.exists_isGradedVertex_of_unlink`: the class at a vertex.
-/

open Set Metric Function Module Manifold3 Diagram HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

open CodeCells (CountsPolygons)
open CodeDarts (IsDartCode)
open Gadget (Gen rowMap countMatrix IsRigidBase keptSet deleteEdge deleteBase)
open _root_.Cancellation (classesIn mem_classesIn_iff SupportedIn)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)}

/-- **The degrees of a code on the homology of its matrix of counts**: the classes of one degree
of the differential of the code are those of the matrix. -/
theorem exists_degreePart_of_classesIn (hc : IsDartCode edge circ) (hgood : IsRigidBase edge P)
    (hadm : IsAdmissibleCode edge P) {T : Set (Gen circ)} {gr : Gen circ → ℤ} {d : ℤ → ℕ}
    (hsupp : ∀ c, hatDifferential edge circ P c = 0 → ∃ c', (∀ x, c' x ≠ 0 → x ∈ T) ∧
      hatDifferential edge circ P c' = 0 ∧
        c' - c ∈ LinearMap.range (hatDifferential edge circ P))
    (hint : DirectSum.IsInternal
      fun j => classesIn (hatDifferential edge circ P) (partialDegree T gr) (some j))
    (hdim : ∀ j, finrank (ZMod 2)
      (classesIn (hatDifferential edge circ P) (partialDegree T gr) (some j)) = d j) :
    (∀ c, rowMap (countMatrix hc P) c = 0 → ∃ c', (∀ x, c' x ≠ 0 → x ∈ T) ∧
      rowMap (countMatrix hc P) c' = 0 ∧
        c' - c ∈ LinearMap.range (rowMap (countMatrix hc P))) ∧
    DirectSum.IsInternal (degreePart (rowMap (countMatrix hc P)) T gr) ∧
    Module.Finite (ZMod 2) (differentialHomology (rowMap (countMatrix hc P))) ∧
    ∀ j, finrank (ZMod 2) (degreePart (rowMap (countMatrix hc P)) T gr j) = d j := by
  classical
  let Φ := Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Gen circ)
  have hΦ : ∀ v, Φ (rowMap (countMatrix hc P) v) = hatDifferential edge circ P (Φ v) :=
    Gadget.linearEquivFunOnFinite_rowMap_countMatrix hc hgood hadm
  let H : differentialHomology (rowMap (countMatrix hc P)) ≃ₗ[ZMod 2]
      (LinearMap.ker (hatDifferential edge circ P) ⧸
        (LinearMap.range (hatDifferential edge circ P)).submoduleOf
          (LinearMap.ker (hatDifferential edge circ P))) :=
    homologyEquivOfEquiv Φ (LinearMap.ext hΦ)
  have hpart : ∀ j, (degreePart (rowMap (countMatrix hc P)) T gr j).map H.toLinearMap =
      classesIn (hatDifferential edge circ P) (partialDegree T gr) (some j) := fun j => by
    refine le_antisymm ?_ fun q hq => ?_
    · rintro _ ⟨_, ⟨c, hcs, rfl⟩, rfl⟩
      refine mem_classesIn_iff.2 ⟨⟨Φ c.1, by rw [LinearMap.mem_ker, ← hΦ, c.2, map_zero]⟩,
        fun x hx => partialDegree_eq_some.2 ?_, rfl⟩
      exact (Finsupp.mem_supported (ZMod 2) _).1 hcs (Finsupp.mem_support_iff.2 hx)
    · obtain ⟨z, hz, rfl⟩ := mem_classesIn_iff.1 hq
      have hker : rowMap (countMatrix hc P) (Φ.symm z.1) = 0 := Φ.injective (by
        rw [hΦ, Φ.apply_symm_apply, map_zero]
        exact LinearMap.mem_ker.1 z.2)
      refine ⟨homologyMk _ ⟨_, hker⟩,
        homologyMk_mem_degreePart fun x hx => partialDegree_eq_some.1 (hz x ?_), ?_⟩
      · simpa [Φ] using hx
      · exact congrArg Submodule.Quotient.mk (Subtype.ext (Φ.apply_symm_apply z.1))
  refine ⟨fun c hcz => ?_, ?_, finite_differentialHomology _, fun j => ?_⟩
  · obtain ⟨c', h1, h2, v, hv⟩ := hsupp (Φ c) (by rw [← hΦ, hcz, map_zero])
    refine ⟨Φ.symm c', fun x hx => h1 x (by simpa [Φ] using hx), Φ.injective ?_,
      Φ.symm v, Φ.injective ?_⟩
    · rw [hΦ, Φ.apply_symm_apply, h2, map_zero]
    · rw [hΦ, Φ.apply_symm_apply, hv, map_sub, Φ.apply_symm_apply]
  · rw [show (fun j => classesIn (hatDifferential edge circ P) (partialDegree T gr) (some j)) =
      fun j => (degreePart (rowMap (countMatrix hc P)) T gr j).map H.toLinearMap from
      funext fun j => (hpart j).symm] at hint
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
    obtain ⟨h1, h2⟩ := hint
    refine ⟨?_, Submodule.map_injective_of_injective H.injective ?_⟩
    · exact (iSupIndep_map_orderIso_iff (Submodule.orderIsoMapComap H)).1 h1
    · rw [Submodule.map_iSup, h2, Submodule.map_top, LinearEquiv.range]
  · rw [← hdim, ← hpart, LinearEquiv.finrank_map_eq]

variable {hc : IsDartCode edge circ} {E : PD} {o : E.Crossing → Fin m × ZMod 4}
  {L k N : E.Crossing → ℕ}

/-- **The class at a vertex**: at a state whose resolution presents a trivial link of `r + 1`
components the periodic domains have rank `r` and a graded class of torsion generators carries
the homology of the vertex, with binomial dimensions. -/
theorem exists_isGradedVertex_of_unlink (I : BP.MoveInputs)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J)
    (hjoin : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (D D' : PointedDiagram), D.k = 1 → D'.k = 1 →
        D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
          D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hCR : CarriesResolutions E hc P o L k N) {a b : E.Crossing → Fin m}
    (hab : ∀ i, a i = Gadget.pt hc (o i) (k i) ∧ b i = Gadget.pt hc (o i) 0) (s : E.State)
    {R : PD} (hR : E.IsResolution (fun c => some (s c)) R) (oR : R.Orientation) {r : ℕ}
    (Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (r + 1))
    (hLk : R.IsDiagramOfSphere oR Lk) (hiso : Lk.IsotopicB (Knot.unlink (r + 1)).toSphere) :
    finrank ℤ (Gadget.periodicDomains edge P a b s) = r ∧
      ∃ T gr, Gadget.IsGradedVertex hCR.strip hCR.dist a b s T gr ∧
        DirectSum.IsInternal
          (degreePart (Gadget.vertexDifferential hCR.strip hCR.dist s) T gr) ∧
        Module.Finite (ZMod 2)
          (differentialHomology (Gadget.vertexDifferential hCR.strip hCR.dist s)) ∧
        ∀ j, finrank (ZMod 2)
          (degreePart (Gadget.vertexDifferential hCR.strip hCR.dist s) T gr j) =
            if 0 ≤ j then r.choose j.toNat else 0 := by
  classical
  refine Gadget.exists_isGradedVertex hCR.rigid hCR.admissible hab (hCR.meets _ _)
    fun m' e he hR' hr hc' hgood hadm => ?_
  have hR₀ : E.IsResolution (fun c => if c ∈ Finset.univ then some (s c) else none) R := by
    simpa using hR
  obtain ⟨Y, _, _, π, hπ, H₁, H₂, α, β, w, hd, hcode⟩ :=
    hCR.cover Finset.univ s R hR₀ oR Lk hLk e he hR' hr
  obtain ⟨M, _, _, _, _, _, _, oM, ⟨f⟩⟩ := exists_smooth_cover (Nat.succ_pos r) Lk hπ
  have hcode' : IsCellCode (f.symm '' H₁ ∩ f.symm '' H₂) (uncurry fun i => f.symm ∘ α i)
      (uncurry fun i => f.symm ∘ β i) (f.symm w) (deleteEdge e hR' (hc := hc))
      (fun p => circ (e p.1, p.2)) (deleteBase hc e P) := by
    rw [← Set.image_inter f.symm.injective]
    exact hcode.image f.symm.isEmbedding
  refine ⟨finrank_periodicDomains_of_unlink oM hiso hπ f (hd.image f.symm) hcode' hgood.faces
    hadm hc', ?_⟩
  obtain ⟨T, gr, h1, h2, h3, -, h5, h6, h7⟩ := exists_graded_homology_of_unlink I hcounts oM
    (hjoin M oM) hiso hπ f (hd.image f.symm) hcode' hgood.faces hadm hc'
  obtain ⟨hs, hi, hfin, hdim⟩ := exists_degreePart_of_classesIn hc' hgood hadm h5 h6 h7
  refine ⟨T, gr, ?_, h1, h2, h3, hs, hi, hfin, hdim⟩
  by_contra hT
  have e0 := h7 0
  rw [show classesIn (hatDifferential (deleteEdge e hR' (hc := hc)) (fun p => circ (e p.1, p.2))
      (deleteBase hc e P)) (partialDegree T gr) (some 0) = ⊥ from
    (Submodule.eq_bot_iff _).2 fun q hq => by
      obtain ⟨z, hz, rfl⟩ := mem_classesIn_iff.1 hq
      rw [show z = 0 from Subtype.ext (funext fun x => by_contra fun hne =>
        hT ⟨x, (partialDegree_eq_some.1 (hz x hne)).1⟩), Submodule.Quotient.mk_zero]] at e0
  simp at e0

end FloerAnalysis.BDC

end
