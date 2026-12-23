/-
Flat discs with null meridians from algebraically dual spheres on the sheets of a cyclic covering.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedStageFamily
import Canon.Lemmas.DiscEmbedding.Main.BackEndSheets
import Canon.Lemmas.DiscEmbedding.Main.SheetLifts
import Canon.Lemmas.DiscEmbedding.Main.WitnessedDiscs
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndSheets.Front
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.PairTube.SocketSign
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.RootWitness
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.RoundExists
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.SheetStoreys
import Canon.Lemmas.DiscEmbedding.Tower.RootTowers
import Canon.Lemmas.Port.Topology.FundamentalGroupFG
import Canon.Lemmas.Port.Topology.UniversalCover

/-!
# Discs from dual spheres over a cyclic covering

Generic discs and framed spheres in a four-manifold are lifted to a simply connected quotient
covering with cyclic group, where their sheet numbers are those of dual families. Given the node
step, the discs are replaced by disjoint flat discs which are fibres of the given thickenings over
the rims and whose meridians die off the discs: the front end makes the spheres geometric duals,
the back end makes first stages, their turned sockets carry storeys with witnesses, and the tower
models give the discs.

## Main results

* `DiscEmbedding.exists_flatDiscs_of_sheetDuals`: the discs.
-/

open Set Metric Function Filter Manifold OpenPartialHomeomorph Module Complex
open scoped Manifold ContDiff Topology

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace DiscEmbedding

open scoped Classical in
/-- **Disc embedding with cyclic group**, given the node step. -/
theorem exists_flatDiscs_of_sheetDuals {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] [IsManifold (𝓡∂ 4) 1 M]
    {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {G : Type*} [Group G] [IsCyclic G]
    [MulAction G E] {p : E → M} (hp : IsQuotientCoveringMap p G)
    (o : Manifold.Orientation (𝓡∂ 4) M) {ι : Type} [Finite ι]
    (f : ι → Plane → M) (F : ι → Plane × Plane → M) (g : ι → Manifold.FramedImmersedSphere M)
    (fl : ι → Plane → E) (gl : ι → TwoSphere × Plane → E)
    (hf : ∀ i, IsGenericDiscImmersion (f i) ∧ IsNormalThickening (f i) (F i))
    (hdisj : Pairwise fun i j => Disjoint (f i '' Metric.sphere 0 1) (f j '' Metric.sphere 0 1))
    (hfl : ∀ i, Continuous (fl i) ∧ ∀ x, p (fl i x) = f i (univUnitBall x))
    (hgl : ∀ j, Continuous (gl j) ∧ ∀ q, p (gl j q) = (g j).toFun q)
    (hfg : ∀ i j, ∀ᶠ v in 𝓝[≠] (0 : Plane),
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f i ∘ univUnitBall) ((g j).pushoff v) ∧
      ∀ x : G, sheetNumber (Manifold.Orientation.euclidean 2)
        (sphereOrientation 2) o (f i ∘ univUnitBall) ((g j).pushoff v) (fl i)
        (fun u => gl j (u, v)) x = if i = j ∧ x = 1 then 1 else 0)
    (hgg : ∀ i j, ∀ᶠ v in 𝓝[≠] (0 : Plane),
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g i).core ((g j).pushoff v) ∧
      ∀ x : G, sheetNumber (sphereOrientation 2) (sphereOrientation 2) o
        (g i).core ((g j).pushoff v) (fun u => gl i (u, 0)) (fun u => gl j (u, v)) x = 0)
    (hmu : ∀ i, (∑ᶠ q : TwoSphere × TwoSphere,
      if q.1 ≠ q.2 ∧ gl i (q.1, 0) = gl i (q.2, 0) then
        intersectionSign (sphereOrientation 2) (sphereOrientation 2) o
          (g i).core (g i).core q.1 q.2 else 0) = 0)
    (hN : IsNodeStep M) :
    ∃ (e : ι → closedBall (0 : Plane) 1 × Plane → M) (r : ι → Plane → Plane),
      (∀ i, TopManifold.IsFlatDiscEmbedding (e i) ∧ Continuous (r i) ∧ Injective (r i) ∧
        r i 0 = 0 ∧ (∀ v, r i v 1 = 0 ↔ v 1 = 0) ∧
        ∀ (x : closedBall (0 : Plane) 1) v, ‖(x : Plane)‖ = 1 →
          e i (x, v) = F i ((x : Plane), r i v)) ∧
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧
      ∀ i, ∃ m : C(Circle,
        ↥((⋃ j, range fun x : closedBall (0 : Plane) 1 => e j (x, 0))ᶜ)),
        (∀ z : Circle, (m z : M) = e i (⟨0, mem_closedBall_self zero_le_one⟩,
          Surface.circlePlane z)) ∧ m.Nullhomotopic := by
  have hcov := hp.isCoveringMap
  choose fc hfc hpfc hfcl using fun i => exists_closedDisc_lift hcov
    (isTubeOn_of_isNormalThickening (hf i).2).contMDiffOn_core.continuousOn (hfl i).1 (hfl i).2
  obtain ⟨f', F', g', G', fl', h, hres, hc, hdiag, hone, hgen, hflc, hflp, hlam, hmu'⟩ :=
    exists_dualTubeFamily_of_sheets hp o f F g (fun i => (hf i).1) (fun i => (hf i).2) hdisj hfc
      hpfc (fun j => (hgl j).1) (fun j => (hgl j).2) (fun i j => (hfg i j).mono fun v hv =>
        ⟨hv.1, fun x => by
          rw [show fc i ∘ univUnitBall = fl i from funext (hfcl i)]; convert hv.2 x⟩) hgg hmu
  let oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) :=
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation
  obtain ⟨δ, b, P, c, L, hC', hPr, hPX, hs, hPo, hrim, hdisc, hdual, hL, hLp, -, hsheet⟩ :=
    exists_firstStages_of_sheets hp o oc h hc hdiag hone hgen hflc hflp
      (fun a c x _ => hlam a c x) hmu'
  obtain ⟨x, hdual⟩ := Classical.axiom_of_choice hdual
  have hXc : IsClosed (collarUnion F' δ) := (isCompact_collarUnion h.disc δ).isClosed
  have := Port.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 4) (N := M)
  have := Port.locallyPathConnectedSpace_of_isLocalHomeomorph hcov.isLocalHomeomorph
  let _ : CommGroup G := IsCyclic.commGroup
  have hloc := hcov.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace 4) E := hloc.pullbackChartedSpace
  have := hloc.isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  have : T2Space E := ⟨fun a b hab => if he : p a = p b
    then hcov.isSeparatedMap a b he hab else separated_by_continuous hcov.continuous he⟩
  obtain ⟨ε, ⟨hεr, htube, hsc, δ', hδ', hδr, hsock, j, PA, A, PB, B, hA, hB, hneg, -, hpc,
      hnull⟩, hε⟩ :=
    ((P.eventually_exists_sheetStoreys (T := G') hp
      (hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞) finrank_euclideanSpace_fin hPo hXc
      hPX hdual (fun i => (h.sphere i).contMDiff) (fun i a => (h.sphere i).bijective_mfderiv (a, 0))
      h.core hs hL hLp hsheet 3).and self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  have hε16 : 16 * ε ≤ P.radius := by linarith
  have hX₀c : IsClosed (collarUnion F' δ ∪ ⋃ i, P.stage ε i) :=
    hXc.union (isClosed_iUnion_of_finite fun i => (P.isCompact_stage hε hε16 i).isClosed)
  have hT := fun s k => P.turnedSocket_spec (hsock k s) (j s k)
  obtain ⟨n, q, hq, a, cr, φ, N, κ, hFr, hplanar⟩ :=
    P.exists_pairedStages ε δ' j hε hεr hδ' hδr hsock
  obtain ⟨S, W, Q, hS, hSX, hW, hloop, hsep, hnegW⟩ := exists_witnessedStoreys (by simp) hX₀c
    (fun k => (hT true k).1) (fun k => (hT false k).1)
    (fun k t => Or.inr (((hT false k).2.2 _).2 rfl)) hA hB hneg hpc hnull (m := 6)
    fun {X' κ _ Cr Q' S'} hCr hX' hc' hCt hQ' hQl => by
      obtain ⟨R, hR1, -, hR2⟩ := exists_round (o := o) (ν := _root_.Orientation.prod oc oc) hX'
        hc' hCt
        (fun k => by
        obtain ⟨i, hi⟩ | ⟨i, hi⟩ := hCr ⟨k, rfl⟩
        all_goals
          rw [← hi]
          exact PairedDiscs.preservesAt_turnedSocket hPo hε hε16 hδ' hδr _ _ _) le_rfl hQ' hQl
        (m := 6) le_rfl
      exact ⟨R, hR1, hR2⟩
  -- the numbering of the sockets by the handles of the models
  let side : (Σ i, Fin (n i) × Bool) → {k // k ∈ P.couples} ⊕ {k // k ∈ P.couples} :=
    fun a => if (q a).2 then Sum.inl (q a).1 else Sum.inr (q a).1
  let C : (Σ i, Fin (n i) × Bool) → ℂ × ℂ → M :=
    fun a => P.turnedSocket ε δ' (j (q a).2 (q a).1) (q a).2 (q a).1
  have hside : ∀ a, Sum.elim (fun k => P.turnedSocket ε δ' (j true k) true k)
      (fun k => P.turnedSocket ε δ' (j false k) false k) (side a) = C a := fun a => by
    simp only [side, C]
    cases (q a).2 <;> rfl
  have hback : ∀ a, Sum.elim (fun k => (k, true)) (fun k => (k, false)) (side a) = q a :=
    fun a => by
    simp only [side]
    generalize q a = z
    rcases z with ⟨k, _ | _⟩ <;> rfl
  have hinj : Injective side := fun a b hab => hq.1 ((hback a).symm.trans
    ((congrArg (Sum.elim _ _) hab).trans (hback b)))
  have hsurj : Surjective side := by
    rintro (k | k)
    · obtain ⟨a, ha⟩ := hq.2 (k, true)
      exact ⟨a, by simp [side, ha]⟩
    · obtain ⟨a, ha⟩ := hq.2 (k, false)
      exact ⟨a, by simp [side, ha]⟩
  have hC : ∀ a, IsTube (𝓡∂ 4) circlePeriods (C a) := fun a => (hT (q a).2 (q a).1).1
  obtain ⟨e, r₁, hr₁, he, hd, hb, hm⟩ := exists_flatDiscs_of_witnessedStages hcov
    hp.surjective hN h.disc hC' hε hε16 hrim hdisc htube hsc hC (m := fun _ => 6)
    (fun _ => le_rfl) (fun a => hside a ▸ hS (side a)) (fun a => hside a ▸ hSX (side a))
    (fun a => hW (side a)) (fun a => hloop (side a)) (fun a b hab => hsep _ _ (hinj.ne hab))
    (P.exists_turnedSocket_sides hε hεr hXc hPX htube hδ' hδr hsock hq.1
      (fun a => j (q a).2 (q a).1) (fun a => (hS (side a)).isCompact.isClosed)
      (fun a => (hside a ▸ hSX (side a)).subset) fun a => by
        obtain ⟨r, hr, hr'⟩ := (hside a ▸ hS (side a)).exists_collar (fun _ => hC a) ()
        exact ⟨r, hr, fun z w hz hw hm => (hr' z w hz hw hm).2.2⟩)
    (fun a t => by
      simp only [C]
      rw [(hT (q a).2 (q a).1).2.1]
      cases (q a).2
      · simpa [PairedDiscs.socket_false] using
          P.longitude_line_notMem hPX htube hε hεr (q a).1.2 (δ := δ') t
      · simpa [PairedDiscs.socket_true] using
          P.meridian_line_notMem htube (q a).1.2 hδ' hδr (t : ℂ))
    (by rwa [hsurj.iUnion_comp fun b => S b ∪ W b])
    (P.exists_stageModels hε hε16 hXc hPX htube (hC'.exists_rimBox P hrim)
      (C := C) hFr hplanar)
  choose r hrc hri hr0 hrax hr using fun i =>
    exists_fibreSqueeze (hres i) hr₁
  exact ⟨e, r, fun i => ⟨he i, hrc i, hri i, hr0 i, hrax i, fun x v hx =>
    (hb i ⟨x, mem_sphere_zero_iff_norm.2 hx⟩ v).trans (hr i _ v hx)⟩, hd, hm⟩

end DiscEmbedding

end
