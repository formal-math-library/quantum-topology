/-
The hat homology of the double cover branched along a trivial link.
-/
import Canon.Lemmas.BranchedCover.Sphere
import Canon.Lemmas.FloerAnalysis.BDC.HomeomorphTransport
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandPairTorsion
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.DoubledFamily
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.UnlinkDouble
import Canon.Lemmas.FloerAnalysis.BDC.SmoothCover
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotRigid
import Canon.Lemmas.FloerAnalysis.INV.Proofs.GenusOneDiagram
import Canon.Lemmas.FloerAnalysis.MINUS.Rigid
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardDiagram

/-!
# The double cover of the trivial link

A double cover of the sphere branched along a trivial link of `r + 1` components has, for
`r ≥ 1`, a Heegaard diagram of genus `r` whose two families coincide, hence a pointed diagram
which is a band pair; it is a connected sum of `r` copies of `S² × S¹`.  So its combinatorial hat
homology has dimension `2 ^ r`, as it has for the sphere when `r = 0`, and in every admissible
diagram it is carried by `r.choose j` generators in each degree `j`.

## Main results

* `FloerAnalysis.BDC.finrank_eq_two_pow_of_unlink`: the dimension.
* `FloerAnalysis.BDC.exists_isBandPair_of_unlink`: the band pair.
* `FloerAnalysis.BDC.hasBinomialCarrier_of_unlink`: the carrier.
-/

open Set Metric Function Module Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

open CodeCells (CountsPolygons)

variable {r : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (r + 1)}
  {Y : Type*} [TopologicalSpace Y] {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

variable (o) in
/-- **A band pair for the cover of a trivial link**: for `r ≥ 1` a closed oriented manifold
homeomorphic to a double cover branched along a trivial link of `r + 1` components has a pointed
diagram with one basepoint and `r` circles of each kind which is a band pair. -/
theorem exists_isBandPair_of_unlink (hr : 0 < r)
    (hL : L.IsotopicB (Knot.unlink (r + 1)).toSphere) (hπ : IsDoubleBranchedCover π L.carrier)
    (e : M ≃ₜ Y) :
    ∃ (D : PointedDiagram) (G : Fin D.d → ℝ × ℝ → D.Surface),
      D.k = 1 ∧ D.IsDiagramOf o ∧ D.d = r ∧ Isotopy.IsBandPair D G := by
  obtain ⟨L₀, Y₀, _, _, π₀, H₁, H₂, a, hL₀, hπ₀, hd⟩ := UnlinkChord.exists_isHeegaardDiagram hr
  obtain ⟨f⟩ := nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic (Nat.succ_pos r)
    (hL.trans hL₀.symm) (BranchedCover.isDoubleBranchedCover_comp_homeomorph hπ e) hπ₀
  exact exists_isBandPair_of_isHeegaardDiagram o hr (hd.image f.symm)

/-- The unlink of one component is the unknot. -/
theorem toSphere_unlink_one : (Knot.unlink 1).toSphere = Knot.unknot.toSphere :=
  congrArg _ (Knot.Link.ext fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Knot.unlink_apply_eq, show ((0 : Fin 1) : ℕ) = 0 from rfl, Knot.unlinkCurve_zero]
    rfl)

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A double cover branched along the unknot is the sphere. -/
theorem nonempty_homeomorph_sphere_of_unknot
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hL : L.IsotopicB (Knot.unlink 1).toSphere) (hπ : IsDoubleBranchedCover π L.carrier)
    (e : M ≃ₜ Y) : Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨f⟩ := nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic
    (Nat.succ_pos 0)
    (L := L) (L' := Knot.unknot.toSphere) (toSphere_unlink_one ▸ hL)
    (BranchedCover.isDoubleBranchedCover_comp_homeomorph hπ e)
    (p' := BranchedCover.sphereSq) (by
      rw [Knot.OpenBook.carrier_unknot_toSphere]
      exact ⟨fun _ hx => BranchedCover.isEvenlyCovered_sphereSq hx, fun b hb =>
        (BranchedCover.exists_charts_sq_iff_polarDouble _ _ b).1
          (BranchedCover.exists_charts_sphereSq hb)⟩)
  exact ⟨f⟩

/-- The sphere, split into two hemispheres with no circles, has a line as hat homology. -/
theorem isHatHomology_zmod_sphere :
    IsHatHomology (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ZMod 2) := by
  have h := Manifold3.isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
    (EuclideanSpace.single 0 1) (by simp)
  obtain ⟨w, hw⟩ := h.inter_nonempty
  refine ⟨0, _, _, fun i => i.elim0, fun i => i.elim0, w, 0, id, fun q => q.1, ∅,
    Manifold3.isHeegaardDiagram_zero_iff.2 h, ?_, fun d => d.1.elim0, fun _ _ _ d => d.1.elim0, ?_⟩
  · refine ⟨fun p => p.elim0, fun p => p.elim0, ⟨fun p => p.elim0, fun y => ?_⟩, fun p => p.elim0,
      fun p => p.elim0, fun p => p.elim0, fun d => d.1.elim0,
      ⟨⟨hw, fun hy => ?_⟩, fun d => d.1.elim0⟩, fun d => d.1.elim0, fun y hy hwy => absurd ?_ hwy⟩
    · simp
    · rcases hy with ⟨⟨i, -⟩, -⟩ | ⟨⟨i, -⟩, -⟩ <;> exact i.elim0
    · simp only [region, range_eq_empty, union_empty, sdiff_empty] at hy ⊢
      rw [h.isConnected_inter.isPreconnected.connectedComponentIn hy]
      exact hw
  · have h1 := Surgery.finrank_hatHomology_genus_zero (m := 0) (edge := id)
      (circ := fun q => q.1) (P := ∅)
    have := Module.finite_of_finrank_eq_succ h1
    exact ⟨LinearEquiv.ofFinrankEq _ _ ((finrank_self _).trans h1.symm)⟩

/-- **The dimension**: from the invariance under moves, the counts of discs on nice diagrams and
the joining of admissible diagrams, every combinatorial hat homology of a double cover branched
along a trivial link of `r + 1` components has dimension `2 ^ r`. -/
theorem finrank_eq_two_pow_of_unlink [T2Space Y] (I : BP.MoveInputs)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J)
    (hjoin : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (D D' : PointedDiagram), D.k = 1 → D'.k = 1 →
        D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
          D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hL : L.IsotopicB (Knot.unlink (r + 1)).toSphere) (hπ : IsDoubleBranchedCover π L.carrier)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (hV : IsHatHomology Y V) :
    finrank (ZMod 2) V = 2 ^ r := by
  obtain ⟨M, _, _, _, _, _, _, o, ⟨e⟩⟩ := exists_smooth_cover (Nat.succ_pos r) L hπ
  have hVM := isHatHomology_of_homeomorph e.symm hV
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨f⟩ := nonempty_homeomorph_sphere_of_unknot hL hπ e
    rw [finrank_eq_of_isHatHomology I hcounts (fun _ => CodeCells.indexOneDomainsArePolygons) o
      (hjoin M o) hVM (isHatHomology_of_homeomorph f.symm isHatHomology_zmod_sphere), finrank_self,
      pow_zero]
  · obtain ⟨D, G, hk, hD, rfl, hG⟩ := exists_isBandPair_of_unlink o hr hL hπ e
    exact finrank_eq_two_pow_of_isBandPair I hcounts (hjoin M o) hk hD hG hVM

variable [CompactSpace M] [ConnectedSpace M]

/-- **A diagram of the sphere with one generator**: a manifold homeomorphic to a double cover
branched along the unknot has a diagram with one basepoint and one generator that has degree
zero over itself only. -/
theorem exists_unique_generator_of_unknot
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hL : L.IsotopicB (Knot.unlink 1).toSphere) (hπ : IsDoubleBranchedCover π L.carrier)
    (e : M ≃ₜ Y) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ D : PointedDiagram, D.k = 1 ∧ D.IsDiagramOf o ∧ D.IsAdmissible ∧
      Nonempty (Unique D.Generator) ∧
      ∀ (x : D.Generator) (m : ℤ), D.HasDegreeDifference x x m → m = 0 := by
  obtain ⟨f⟩ := nonempty_homeomorph_sphere_of_unknot hL hπ e
  have h := (Manifold3.isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
    (EuclideanSpace.single 0 1) (by simp)).image f.symm
  have hd : Manifold3.IsHeegaardDiagram 0 _ _ (fun i : Fin 0 => i.elim0) (fun i => i.elim0) :=
    Manifold3.isHeegaardDiagram_zero_iff.2 h
  obtain ⟨w, hw⟩ := h.inter_nonempty
  obtain ⟨X, i1, i2, i3, i4, i5, i6, oX, C, K₁, K₂, a', b', w', ι, hs, -⟩ :=
    Surgery.exists_isSmoothDiagram_of_isHeegaardDiagram o hd
      (fun p hp => isEmptyElim (mem_iUnion.1 hp.1).choose) (w := w)
      ⟨hw, fun hp => by rcases hp with hp | hp <;> exact isEmptyElim (mem_iUnion.1 hp).choose⟩
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    Diag.exists_generic_complexStructure hs.isOfType oX (finite_empty (α := X))
  have : Nonempty S := ⟨Φ.symm w'⟩
  obtain ⟨D, hk, -, hD, hA, hu⟩ :=
    INV.exists_isDiagramOf_genus_one (hs.isComplexHeegaardDiagram hoS hΦ)
  refine ⟨D, hk, hD, hA, hu, fun x m hm => ?_⟩
  have hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u := fun u => by
    obtain ⟨l, hl⟩ := Diag.isNull_sphere_three (u.comp ⟨f.symm, f.symm.continuous⟩)
    exact ⟨l.comp ⟨f, f.continuous⟩, fun y => by simpa using hl (f y)⟩
  have : Subsingleton (Fin D.k) := hk.symm ▸ inferInstance
  obtain ⟨φ, μ, nw, hμ, hn, rfl⟩ := hm
  obtain ⟨φ₀, μ₀, nw₀, hμ₀, hn₀, h₀⟩ := PointedDiagram.hasDegreeDifference_self x
  let i₀ : Fin D.k := ⟨0, by omega⟩
  have := (PointedDiagram.rigid_of_periodic_null D
    (fun φ hφ p hp => hD.eq_zero_of_forall_isNull hk hM hφ p hp) i₀ (D.w_notMem i₀) hμ hμ₀
    (hn i₀) (hn₀ i₀) (hn i₀) (hn₀ i₀)).1
  rw [maslovDifference, Fintype.sum_subsingleton _ i₀] at h₀ ⊢
  omega

/-- **The binomial carrier**: in every admissible diagram with one basepoint of a manifold
homeomorphic to a double cover branched along a trivial link of `r + 1` components, at generic
paths the hat complex is equivalent to a complex without differential with `r.choose j`
generators in degree `j`. -/
theorem hasBinomialCarrier_of_unlink (I : BP.MoveInputs)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hL : L.IsotopicB (Knot.unlink (r + 1)).toSphere)
    (hπ : IsDoubleBranchedCover π L.carrier) (e : M ≃ₜ Y) {D' : PointedDiagram} (hk' : D'.k = 1)
    (hD' : D'.IsDiagramOf o) (hA' : D'.IsAdmissible) (A' : AnalyticData D') :
    A'.HoldsForGenericPath fun J => HasBinomialCarrier r D' J := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨D, hk, hD, hA, ⟨hu⟩, hzero⟩ := exists_unique_generator_of_unknot hL hπ e o
    have h := hjoin D D' hk hk' hD hD' hA hA'
    obtain ⟨A⟩ := Diag.nonempty_analyticData D
    obtain ⟨P, P', hP, ⟨U, hU, hUd, hUP⟩, he⟩ :=
      (BP.areEquivalentForAllData_of_joined I (INV.isFiltered_empty h.1)
        (INV.reflTransGen_filteredStep ⟨D, ∅⟩ rfl h.2).2).2 A A'
    obtain ⟨J₀, -, -, hJ₀⟩ := A.exists_generic_near_complexStructure hP Filter.univ_mem
    have h0 : D.hatDifferential J₀ = 0 := by
      refine Finsupp.lhom_ext fun x b => Finsupp.ext fun y => ?_
      rw [LinearMap.zero_apply, Finsupp.zero_apply, ← mul_one b, ← smul_eq_mul,
        ← Finsupp.smul_single, map_smul, Finsupp.smul_apply]
      by_contra hne
      have h1 := PointedDiagram.hasDegreeDifference_of_mem_support (J := J₀) (x := x) (y := y)
        (Finsupp.mem_support_iff.2 fun h => hne (by rw [h, smul_zero]))
      rw [Subsingleton.elim y x] at h1
      exact one_ne_zero (hzero x 1 h1)
    refine ⟨U, hU, hUd, fun J hJ => ⟨D.Generator, inferInstance, D.HasDegreeDifference,
      fun _ => 0, ?_, fun x y m => ?_, fun j => ?_⟩⟩
    · have := (he _ J.1 hJ₀ (hUP J hJ)).1
      rwa [h0] at this
    · obtain rfl : x = y := Subsingleton.elim _ _
      exact ⟨fun hm => by simpa using hzero x m hm, fun hm => by
        simpa [hm] using PointedDiagram.hasDegreeDifference_self x⟩
    · rcases lt_trichotomy j 0 with hj | rfl | hj
      · rw [if_neg (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun x _ => hj.ne'
      · simp
      · rw [if_pos hj.le, Nat.choose_eq_zero_of_lt (by omega), Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        exact fun x _ => hj.ne
  · obtain ⟨D, G, hk, hD, rfl, hG⟩ := exists_isBandPair_of_unlink o hr hL hπ e
    exact hasBinomialCarrier_of_isBandPair I hcounts hjoin hk hD hG hk' hD' hA' A'

end FloerAnalysis.BDC

end
