import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareRealised
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne.Crossed

/-!
# The first square of a stack lies in the old square

A change of the beta curves which keeps the edges around a region leaves in it whole new regions
only. At an unmarked square whose rungs stayed, with marked regions beyond, the new square at the
old corner is one of them and its alpha edge is part of the old one, so a crosscut of the new
square is one of the old square.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.regionSet_subset_of_edgeArcs`;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.SamePlaces.regionSet_subset`;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.SamePlaces.edgeArc_true_subset`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o} {F' : H'.CurveFrame o}

/-- A point inside a closed edge is on the edge of the dart, at some time and side. -/
theorem exists_onEdge_of_mem_edgeArc {a : Bool} {d : H.Dart} {p : S} (hp : p ∈ F.edgeArc a d)
    (hc : p ∉ H.crossings) : ∃ i u v, F.core a i u = p ∧ F.OnEdge a i u v d := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd', he⟩ := F.exists_edgeArc_eq a d
  obtain ⟨u, hu, rfl⟩ := he ▸ hp
  rcases eq_or_mem_uIoo hu with rfl | rfl | hu
  · exact absurd hd.mem_times hc
  · exact absurd hd'.mem_times hc
  refine ⟨i, u, v, rfl, hc, t, σ, ?_, fun y h1 h2 => hfree y h1 ?_, hd⟩
  · rcases le_total t t' with h | h
    · rw [uIoo_of_le h] at hu
      cases σ <;> simp at hlt ⊢ <;> linarith [hu.1, hu.2]
    · rw [uIoo_of_ge h] at hu
      cases σ <;> simp at hlt ⊢ <;> linarith [hu.1, hu.2]
  · rcases le_total t t' with h | h
    · rw [uIoo_of_le h] at hu
      cases σ <;> simp at hlt h2 ⊢ <;> linarith [hu.1, hu.2]
    · rw [uIoo_of_ge h] at hu
      cases σ <;> simp at hlt h2 ⊢ <;> linarith [hu.1, hu.2]

/-- The closure of the region of a dart has the inner points of its edges. -/
theorem OnEdge.core_mem_closure {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} {d : H.Dart}
    (h : F.OnEdge a i u v d) :
    F.core a i u ∈ closure (H.regionSet (CurveSystem.dartRegion F.isTransverse d)) :=
  mem_closure_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (((F.continuous_band a i).comp (by fun_prop : Continuous fun w : ℝ => (u, sgn v * w))).tendsto'
      0 _ (by simp))) h.dartRegion

variable (F)

/-- A point of a circle, off the crossings, on the boundary of a region with one face is on an
edge of the face. -/
theorem exists_edgeArc_of_mem_closure (hne : ∀ a i, (F.times a i).Nonempty) {x : H.Dart}
    (hface : ∀ d, dartRegion F.isTransverse d = dartRegion F.isTransverse x → F.SameFace x d)
    {a : Bool} {p : S} (hp : p ∈ closure (H.regionSet (dartRegion F.isTransverse x)))
    (ha : p ∈ H.circleUnion a) (hc : p ∉ H.crossings) :
    ∃ d, F.SameFace x d ∧ p ∈ F.edgeArc a d ∧ p ∈ F.edgeArc a (F.edgeStep a d) := by
  obtain ⟨i, u, rfl⟩ := F.exists_core_eq ha
  obtain ⟨v, hv⟩ := F.exists_sideMem_of_mem_closure (show u ∉ F.times a i from hc) hp
  obtain ⟨d, hd⟩ := F.exists_onEdge (show u ∉ F.times a i from hc) (hne a i) v
  exact ⟨d, hface d (F.sideMem_unique hd.dartRegion hv), hd.core_mem_edgeArc,
    hd.edgeStep.core_mem_edgeArc⟩

variable {F}

/-- A change of the beta curves which keeps the beta edges around a region with one face leaves
whole new regions in it: one that meets it lies in it. -/
theorem regionSet_subset_of_edgeArcs (hne : ∀ a i, (F.times a i).Nonempty) {x : H.Dart}
    (hface : ∀ d, dartRegion F.isTransverse d = dartRegion F.isTransverse x → F.SameFace x d)
    (hα : H'.alphaUnion = H.alphaUnion)
    (hkeep : ∀ d, F.SameFace x d → F.edgeArc false d ⊆ H'.betaUnion) {R' : H'.Region}
    (hmeet : (H'.regionSet R' ∩ H.regionSet (dartRegion F.isTransverse x)).Nonempty) :
    H'.regionSet R' ⊆ H.regionSet (dartRegion F.isTransverse x) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨z, hz', hz⟩ := hmeet
  have hRo : IsOpen (H.regionSet (dartRegion F.isTransverse x)) := by
    rw [regionSet_eq_connectedComponentIn hz]
    exact F.isOpen_complement.connectedComponentIn
  refine IsPreconnected.subset_of_closure_inter_subset ?_ hRo ⟨z, hz', hz⟩ fun q ⟨hq, hqR'⟩ => ?_
  · rw [regionSet_eq_connectedComponentIn hz']
    exact isPreconnected_connectedComponentIn
  by_contra hqR
  have hqc : q ∉ H.complement := fun h => hqR (F.mem_regionSet_of_mem_closure h hq)
  obtain ⟨hqa', hqb'⟩ : q ∉ H'.alphaUnion ∧ q ∉ H'.betaUnion :=
    not_or.1 (regionSet_subset_complement R' hqR')
  rw [hα] at hqa'
  have hqb : q ∈ H.circleUnion false := by
    by_contra h
    exact hqc fun hu => hu.elim hqa' h
  obtain ⟨d, hd, hqd, -⟩ :=
    F.exists_edgeArc_of_mem_closure hne hface hq hqb fun h => hqa' h.1
  exact hqb' (hkeep d hd hqd)

/-- The new region at an old corner lies in the old one, if beyond the rung there the new region
has a base point and the old region at the corner has none. -/
theorem SamePlaces.regionSet_subset {O : H.Dart → H'.Dart} (hO : F.SamePlaces F' O)
    (hsB : ∀ y y', F'.edgeStep false (O y) = O y' → F.edgeStep false y = y')
    (hne : ∀ a i, (F.times a i).Nonempty) (hne' : ∀ l, (F'.times false l).Nonempty) {x : H.Dart}
    (hface : ∀ d, dartRegion F.isTransverse d = dartRegion F.isTransverse x → F.SameFace x d)
    (hα : H'.alphaUnion = H.alphaUnion)
    (hkeep : ∀ d, F.SameFace x d → F.edgeArc false d ⊆ H'.betaUnion)
    (hnear : ∀ p ∈ F.edgeArc false x, ∀ᶠ q in 𝓝 p, q ∈ H'.betaUnion ↔ q ∈ H.betaUnion)
    (hbase : H'.base = H.base) (hx : ∀ l, H.base l ∉ H.regionSet (dartRegion F.isTransverse x))
    (hmark : ∃ l, H'.base l ∈
      H'.regionSet (dartRegion F'.isTransverse (H'.flipDart false (O x))))
    (h₁ : x.1 ≠ (F.edgeStep false x).1)
    (h₂ : (F.edgeStep false (H.flipDart true x)).1 ≠ (F.edgeStep false x).1) :
    H'.regionSet (dartRegion F'.isTransverse (O x)) ⊆
      H.regionSet (dartRegion F.isTransverse x) := by
  set R := dartRegion F.isTransverse x
  have hmeetR := fun R' => regionSet_subset_of_edgeArcs hne hface hα hkeep (R' := R')
  obtain ⟨p, hpA, hpc⟩ : ∃ p ∈ F.edgeArc false x, p ∉ H.crossings := by
    obtain ⟨i, t, t', σ, v, -, -, -, -, he⟩ := F.exists_edgeArc_eq false x
    obtain ⟨q, hq⟩ : (F.edgeArc false x \ H.crossings).Nonempty := closure_nonempty_iff.1
      ⟨_, edgeArc_subset_closure (he ▸ mem_image_of_mem _ left_mem_uIcc)⟩
    exact ⟨q, hq.1, hq.2⟩
  obtain ⟨i, u, v, rfl, hon⟩ := exists_onEdge_of_mem_edgeArc hpA hpc
  have hpc' : F.core false i u ∉ H'.crossings := fun h =>
    hpc ⟨hα ▸ h.1, edgeArc_subset_circleUnion hpA⟩
  -- a short way into the old region stays in one new region, whose closure has the point
  have hcompl : ∀ᶠ q in 𝓝 (F.core false i u), q ∈ H'.complement ↔ q ∈ H.complement := by
    filter_upwards [hnear _ hpA] with q hq
    show ¬(_ ∨ _) ↔ ¬(_ ∨ _)
    rw [hα, hq]
  have ht : Tendsto (fun w : ℝ => F.band false i (u, sgn v * w)) (𝓝[>] 0)
      (𝓝 (F.core false i u)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((F.continuous_band false i).comp
        (by fun_prop : Continuous fun w : ℝ => (u, sgn v * w))).tendsto' 0 _ (by simp))
  obtain ⟨ε, hε, hεR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hon.dartRegion.and (ht.eventually hcompl))
  set L := (fun w : ℝ => F.band false i (u, sgn v * w)) '' Ioo 0 ε
  have hL : IsPreconnected L := isPreconnected_Ioo.image _
    ((F.continuous_band false i).comp
      (by fun_prop : Continuous fun w : ℝ => (u, sgn v * w))).continuousOn
  have hLR : L ⊆ H.regionSet R := image_subset_iff.2 fun w hw => (hεR hw).1
  have hLc : L ⊆ H'.complement := image_subset_iff.2 fun w hw =>
    (hεR hw).2.2 (regionSet_subset_complement _ (hεR hw).1)
  obtain ⟨z, hz⟩ : L.Nonempty := (nonempty_Ioo.2 (show (0 : ℝ) < ε from hε)).image _
  set R' : H'.Region := ConnectedComponents.mk ⟨z, hLc hz⟩
  have hz' : z ∈ H'.regionSet R' := mem_regionSet.2 ⟨hLc hz, rfl⟩
  have hsub : H'.regionSet R' ⊆ H.regionSet R := hmeetR R' ⟨z, hz', hLR hz⟩
  have hcl : F.core false i u ∈ closure (H'.regionSet R') := by
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε from hε)] with w hw
    exact subset_regionSet_of_isPreconnected hL hLc hz hz' ⟨w, hw, rfl⟩
  -- so this is the new region on one of the two sides of the rung
  obtain ⟨l, s, w, hls, hone⟩ := exists_onEdge_of_mem_edgeArc
    (hO.edgeArc_subset hsB hα hne' h₁ h₂ (hkeep x (Relation.EqvGen.refl x)) hpA) hpc'
  obtain ⟨w', hw'⟩ := F'.exists_sideMem_of_mem_closure hone.1 (hls ▸ hcl)
  by_cases hww : w' = w
  · exact F'.sideMem_unique (hww ▸ hw') hone.dartRegion ▸ hsub
  · obtain rfl : w' = !w := Bool.eq_not.2 hww
    obtain ⟨l', hl'⟩ := hmark
    rw [← F'.sideMem_unique hw' hone.flip_side.dartRegion] at hl'
    rw [hbase] at hl'
    exact absurd (hsub hl') (hx l')

/-- The alpha edge of the new region at an old corner is part of the old one, if the old corner is
on no other alpha edge of the old square. -/
theorem SamePlaces.edgeArc_true_subset {O : H.Dart → H'.Dart} (hO : F.SamePlaces F' O)
    (hne : ∀ a i, (F.times a i).Nonempty) {x : H.Dart}
    (hface : ∀ d, dartRegion F.isTransverse d = dartRegion F.isTransverse x → F.SameFace x d)
    (hsquare : ∀ d, F.SameFace x d → d = x ∨ d = F.edgeStep true x ∨ d = F.edgeStep false x ∨
      d = F.edgeStep true (F.edgeStep false x))
    (hα : H'.alphaUnion = H.alphaUnion)
    (hsub : H'.regionSet (dartRegion F'.isTransverse (O x)) ⊆
      H.regionSet (dartRegion F.isTransverse x))
    (h₁ : x.1 ≠ (F.edgeStep false x).1)
    (h₂ : x.1 ≠ (F.edgeStep true (F.edgeStep false x)).1) :
    F'.edgeArc true (O x) ⊆ F.edgeArc true x := by
  set L := F'.edgeArc true (O x) \ H'.crossings
  have hLα : L ⊆ H.circleUnion true := fun q hq =>
    (congrArg (q ∈ ·) hα).mp (edgeArc_subset_circleUnion hq.1)
  have hLc : ∀ q ∈ L, q ∉ H.crossings := fun q hq hqc => by
    have h := (O (⟨q, hqc⟩, 0)).1.2
    rw [(hO (⟨q, hqc⟩, 0)).1] at h
    exact hq.2 h
  obtain ⟨i, t, t', σ, v, -, -, hd, -, he⟩ := F'.exists_edgeArc_eq true (O x)
  have hO₁ : ((O x).1 : S) ∈ F'.edgeArc true (O x) := he ▸ ⟨t, left_mem_uIcc, hd.1.symm⟩
  obtain ⟨q, hq⟩ : L.Nonempty := closure_nonempty_iff.1 ⟨_, edgeArc_subset_closure hO₁⟩
  obtain ⟨l, s, w, rfl, hon⟩ := exists_onEdge_of_mem_edgeArc hq.1 hq.2
  obtain ⟨d, hxd, hqd, hqd'⟩ := F.exists_edgeArc_of_mem_closure hne hface
    (closure_mono hsub hon.core_mem_closure) (hLα hq) (hLc _ hq)
  have hall : ∀ e, F'.core true l s ∈ F.edgeArc true e →
      F'.edgeArc true (O x) ⊆ F.edgeArc true e :=
    fun e he => edgeArc_subset_closure.trans (closure_minimal
      (subset_edgeArc_of_isPreconnected isPreconnected_edgeArc_diff hLα hLc ⟨_, hq, he⟩)
      isClosed_edgeArc)
  -- not the alpha edge opposite
  have hnot : F'.core true l s ∉ F.edgeArc true (F.edgeStep false x) := fun h => by
    rcases eq_or_eq_of_mem_edgeArc ((hO x).1 ▸ hall _ h hO₁) x.1.2 with h' | h'
    exacts [h₁ (Subtype.ext h'), h₂ (Subtype.ext h')]
  rcases hsquare d hxd with rfl | rfl | rfl | rfl
  · exact hall _ hqd
  · rw [F.involutive_edgeStep true] at hqd'
    exact hall _ hqd'
  · exact absurd hqd hnot
  · rw [F.involutive_edgeStep true] at hqd'
    exact absurd hqd' hnot

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
