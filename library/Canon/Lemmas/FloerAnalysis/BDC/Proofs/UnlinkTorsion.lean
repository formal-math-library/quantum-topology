/-
The torsion class in a nice code of the double cover of a trivial link.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.UnlinkHomology
import Canon.Lemmas.FloerAnalysis.HAT.CodeSupport
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.RealisationOne
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CodeDiagram

/-!
# The graded homology of a code of the cover of a trivial link

A double cover of the sphere branched along a trivial link of `r + 1` components is a connected
sum of `r` copies of `S² × S¹`, whose hat homology lies in one torsion class and has binomial
dimensions by degree.  On each nice admissible code of such a manifold this is a class of
generators joined by domains in which the index sum of a domain is four times the drop of one
integer function, so that periodic domains have index zero there, and which carries the homology
with `r.choose j` dimensions in degree `j`.

## Main results

* `FloerAnalysis.BDC.exists_graded_homology_of_unlink`: the class and its dimensions.
-/

open Set Metric Function Module Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

open CodeCells (CountsPolygons)

variable {r : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (r + 1)}
  {Y : Type*} [TopologicalSpace Y] {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g m : ℕ} {H₁ H₂ : Set M} {a b : Fin g → Circle → M} {w : M}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)}

open _root_.Cancellation in
/-- **The graded homology**: in a nice admissible code of a manifold homeomorphic to a double cover
branched along a trivial link of `r + 1` components some class of generators joined by domains has
one integer function that gives the index sums of all domains in it and is lowered by the
differential; the class carries the homology, which is the sum of the classes of each degree, and
those of degree `j` have dimension `r.choose j`. -/
theorem exists_graded_homology_of_unlink (I : BP.MoveInputs)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J)
    (o : Manifold.Orientation (𝓡 3) M)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hL : L.IsotopicB (Knot.unlink (r + 1)).toSphere)
    (hπ : IsDoubleBranchedCover π L.carrier) (e : M ≃ₜ Y)
    (hd : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P)
    (hbs : HasBigonSquareFaces edge P) (hadm : IsAdmissibleCode edge P)
    (hc : CodeDarts.IsDartCode edge circ) :
    ∃ (T : Set {x : Finset (Fin m) // IsGenerator circ x})
      (gr : {x : Finset (Fin m) // IsGenerator circ x} → ℤ),
      (∀ x ∈ T, ∀ y ∈ T, ∀ F, HeegaardFloer.IsDomain edge P F x.1 y.1 →
        DartMap.indexSum (CodeDarts.codeMap hc) (fun d => d.1 ∈ x.1) (fun d => d.1 ∈ y.1) F =
          4 * (gr x - gr y)) ∧
      (∀ x ∈ T, ∀ y ∈ T, ∃ F, HeegaardFloer.IsDomain edge P F x.1 y.1) ∧
      (∀ x y F, HeegaardFloer.IsDomain edge P F x.1 y.1 → (x ∈ T ↔ y ∈ T)) ∧
      (∀ x y, (polygonCount edge P x.1 y.1 : ZMod 2) ≠ 0 →
        partialDegree T gr y = (partialDegree T gr x).map fun k => k - 1) ∧
      (∀ c, hatDifferential edge circ P c = 0 → ∃ c', (∀ x, c' x ≠ 0 → x ∈ T) ∧
        hatDifferential edge circ P c' = 0 ∧
          c' - c ∈ LinearMap.range (hatDifferential edge circ P)) ∧
      DirectSum.IsInternal
        (fun j => classesIn (hatDifferential edge circ P) (partialDegree T gr) (some j)) ∧
      ∀ j : ℤ, finrank (ZMod 2)
          (classesIn (hatDifferential edge circ P) (partialDegree T gr) (some j)) =
        if 0 ≤ j then r.choose j.toNat else 0 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · -- without circles there are no crossings and one empty generator
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain rfl : r = 0 := by
        by_contra hr
        obtain ⟨D, G, hk, hD, hdr, hG⟩ :=
          exists_isBandPair_of_unlink o (Nat.pos_of_ne_zero hr) hL hπ e
        have h1 := finrank_eq_two_pow_of_isBandPair I hcounts hjoin hk hD hG
          (V := hatHomology edge circ P) ⟨0, H₁, H₂, a, b, w, 0, edge, circ, P, hd, hcode, hbs,
            hadm, ⟨LinearEquiv.refl _ _⟩⟩
        rw [Surgery.finrank_hatHomology_genus_zero, hdr] at h1
        exact hr ((Nat.pow_eq_one.1 h1.symm).resolve_left (by omega))
      let _ : Unique {x : Finset (Fin 0) // IsGenerator circ x} :=
        { default := ⟨∅, fun _ i => i.elim0⟩
          uniq := fun x => Subtype.ext (Subsingleton.elim _ _) }
      have hz : ∀ x y : Finset (Fin 0), polygonCount edge P x y = 0 := fun x y => by
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun F _ hF => ?_)
        rcases hF with ⟨-, -, -, -, -, -, d, -⟩ | ⟨-, -, -, -, -, -, d, -⟩ <;>
          exact d.1.elim0
      have h0 : hatDifferential edge circ P = 0 := LinearMap.ext fun v => funext fun y => by
        simp [hatDifferential, Matrix.mulVec, dotProduct, hz]
      have hdeg : ∀ x, partialDegree (univ : Set {x : Finset (Fin 0) // IsGenerator circ x}) 0 x =
          some 0 := fun x => partialDegree_eq_some.2 ⟨mem_univ _, rfl⟩
      refine ⟨univ, 0, fun x _ y _ F _ => by simp [DartMap.indexSum],
        fun x _ y _ => ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun p => p.elim0⟩,
        fun _ _ _ _ => Iff.rfl, fun x y hxy => absurd (by simp [hz]) hxy,
        fun c hc => ⟨c, fun _ _ => mem_univ _, hc, by simp⟩,
        isInternal_classesIn_some (σ := id) injective_id (fun γ x _ => by simp [h0, SupportedIn])
          ((Submodule.eq_bot_iff _).2 fun x hx => ?_),
        fun j => ?_⟩
      · obtain ⟨z, hzs, rfl⟩ := mem_classesIn_iff.1 hx
        have : z = 0 := Subtype.ext (funext fun y => by
          by_contra hne
          exact absurd ((hdeg y).symm.trans (hzs y hne)) (by simp))
        rw [this, Submodule.Quotient.mk_zero]
      · rw [h0, finrank_classesIn_zero]
        simp only [hdeg, Option.some.injEq]
        rcases lt_trichotomy j 0 with hj | rfl | hj
        · simp [hj.ne', hj.not_ge]
        · simp
        · simp [hj.ne, hj.le, Nat.choose_eq_zero_of_lt (show 0 < j.toNat by omega)]
    · exact (circ (⟨0, hm⟩, false)).elim0
  obtain ⟨D, hgd, w', hk, hDo, hA, hw', hc'⟩ :=
    Surgery.exists_pointedDiagram_of_isCellCode o hd hcode hadm hg
  subst hgd
  simp only [Fin.cast_refl, id_comp] at hc'
  have hnice := CodeCells.isNiceDiagram_of_isCellCode hc' hw' hbs
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨J, hJ, G, _, deg₀, gr₀, hcarrier, hgr₀, hcard⟩ := INV.exists_and A.toNearlySymmetricData
    (hcounts D A hnice)
    (hasBinomialCarrier_of_unlink I hcounts hjoin hL hπ e hk hDo hA A)
  obtain ⟨T, gr, h1, h2, h3, h4, h5, h6, h7⟩ := CodeCells.exists_graded_homology hc' hc hk hw'
    hbs hadm hJ (CodeCells.realisesIndexOne hnice) (CodeCells.indexOneDomainsArePolygons hnice)
    hcarrier hgr₀ (n := r) fun j => by rw [hcard, hcard, ite_choose_symm]
  exact ⟨T, gr, h1, h2, h3, h4, h5, h6, fun j => by rw [h7, hcard]⟩

end FloerAnalysis.BDC

end
