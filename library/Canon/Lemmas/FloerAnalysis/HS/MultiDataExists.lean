/-
Data for holomorphic polygons exist on every multi-diagram.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# Data for polygons exist on every multi-diagram

As no point lies on three families, near every point the circles of a multi-diagram are those of
two transverse families, so finitely many points off them meet every region.  An open set about
the diagonal and the divisors of these points can be taken with closure off all the tori, and the
complex structure of the symmetric product is nearly symmetric for it and any two families.

Finitely many diagrams on one surface have one choice of these: the points of each move in their
regions off the circles of the others, and one open set avoids all the tori, so the pairs that two
of the diagrams share have one space of paths.

## Main results

* `FloerAnalysis.MultiDiagram.exists_preconnected_cover`: the four pieces at a point.
* `FloerAnalysis.MultiDiagram.exists_common_data`: one choice of marked points, open set and
  metric for finitely many diagrams on one surface.
* `FloerAnalysis.MultiDiagram.exists_multiAnalyticData_subset`,
  `nonempty_multiAnalyticData`: a multi-diagram has data `(η, V)`, with given marked points.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.MultiDiagram

variable {n : ℕ} (D : MultiDiagram n)

/-- Near every point of a multi-diagram the part off all the circles is covered by four
preconnected sets off them. -/
theorem exists_preconnected_cover (p : D.Surface) :
    ∃ U ∈ 𝓝 p, ∃ P : Bool × Bool → Set D.Surface,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (⋃ i, ⋃ c, range (D.curve i c))ᶜ) ∧
        U \ (⋃ i, ⋃ c, range (D.curve i c)) ⊆ ⋃ σ, P σ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 D.two_le
  have hfam : ∀ i, CurveFamily.IsCurveFamily (D.curve i) := fun i =>
    Diag.isCurveFamily_of_isSmoothEmbedding (D.curve_isSmoothEmbedding i) (D.curve_disjoint i)
  have hclosed : ∀ i, IsClosed (⋃ c, range (D.curve i c)) := fun i =>
    isClosed_iUnion_of_finite fun c => (isCompact_range ((hfam i).continuous c)).isClosed
  -- two families which hold all the circles through the point
  obtain ⟨i, j, hij, hoff⟩ : ∃ i j, i ≠ j ∧
      ∀ l, l ≠ i → l ≠ j → p ∉ ⋃ c, range (D.curve l c) := by
    by_cases h : ∃ i, p ∈ ⋃ c, range (D.curve i c)
    · obtain ⟨i, hi⟩ := h
      by_cases h' : ∃ j, j ≠ i ∧ p ∈ ⋃ c, range (D.curve j c)
      · obtain ⟨j, hji, hj⟩ := h'
        refine ⟨i, j, hji.symm, fun l hli hlj hl => ?_⟩
        obtain ⟨a, ha⟩ := mem_iUnion.1 hi
        obtain ⟨b, hb⟩ := mem_iUnion.1 hj
        obtain ⟨c, hc⟩ := mem_iUnion.1 hl
        exact (Set.eq_empty_iff_forall_notMem.1
          (D.no_triple_point i j l hji.symm hlj.symm hli.symm a b c)) p ⟨⟨ha, hb⟩, hc⟩
      · obtain ⟨j, hj⟩ := exists_ne i
        exact ⟨i, j, hj.symm, fun l hli _ hl => h' ⟨l, hli, hl⟩⟩
    · obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin n)
      exact ⟨i, j, hij, fun l _ _ hl => h ⟨l, hl⟩⟩
  refine Diag.exists_preconnected_cover_of_eventually (hfam i) (hfam j) (D.transverse i j hij) ?_
  have hrest : IsClosed (⋃ l ∈ {l | l ≠ i ∧ l ≠ j}, ⋃ c, range (D.curve l c)) :=
    (toFinite _).isClosed_biUnion fun l _ => hclosed l
  filter_upwards [hrest.isOpen_compl.mem_nhds (by
    simp only [mem_compl_iff, mem_iUnion₂, not_exists]
    exact fun l hl => hoff l hl.1 hl.2)] with x hx hxC
  obtain ⟨l, hl⟩ := mem_iUnion.1 hxC
  rcases eq_or_ne l i with rfl | hli
  · exact Or.inl hl
  rcases eq_or_ne l j with rfl | hlj
  · exact Or.inr hl
  exact absurd (mem_iUnion₂.2 ⟨l, ⟨hli, hlj⟩, hl⟩) hx

/-- **Data common to finitely many diagrams on one surface.**  Finitely many points off all the
circles are among marked points that miss all the circles and meet every region of each diagram,
and with them one open set, whose closure misses all the tori, and one metric are data for any two
of the families, in which the complex structure is nearly symmetric.  For diagrams `D a` on the
surface the cover is `exists_preconnected_cover (D a)`. -/
theorem exists_common_data {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] [CompactSpace S] {d : ℕ} {κ : Type*} [Finite κ] {n : κ → ℕ}
    (c : ∀ a, Fin (n a) → Fin d → Circle → S)
    (hc : ∀ a i, CurveFamily.IsCurveFamily (c a i))
    (hcover : ∀ a (p : S), ∃ U ∈ 𝓝 p, ∃ P : Bool × Bool → Set S,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (⋃ i, ⋃ k, range (c a i k))ᶜ) ∧
        U \ (⋃ i, ⋃ k, range (c a i k)) ⊆ ⋃ σ, P σ)
    {W : Set S} (hW : W.Finite) (hoff : Disjoint W (⋃ a, ⋃ i, ⋃ k, range (c a i k))) :
    ∃ (B : Set S) (V : Set (SymmetricProductSpace S d))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      W ⊆ B ∧
      (∀ a, ∀ p ∉ ⋃ i, ⋃ k, range (c a i k),
        ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ k, range (c a i k))ᶜ p) ∧
      (∀ a i, Disjoint (closure V) (torus (range ∘ c a i))) ∧
      ∃ J, ∀ a i b j, IsNearlySymmetric (range ∘ c a i) (range ∘ c b j) B V g J := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hclosed : ∀ a i k, IsClosed (range (c a i k)) := fun a i k =>
    (isCompact_range ((hc a i).continuous k)).isClosed
  have hdense : Dense (⋃ a, ⋃ i, ⋃ k, range (c a i k))ᶜ := by
    have h := (finite_range fun q : Σ a, Fin (n a) => (⋃ k, range (c q.1 q.2 k))ᶜ).dense_sInter
      (forall_mem_range.2 fun q => (isClosed_iUnion_of_finite (hclosed q.1 q.2)).isOpen_compl)
      (forall_mem_range.2 fun q => dense_compl_iUnion_range (hc q.1 q.2))
    rw [sInter_range, ← compl_iUnion, iUnion_sigma] at h
    exact h
  -- the points of each diagram move in their regions off all the circles
  have hpts : ∀ a, ∃ B : Set S, B.Finite ∧ Disjoint B (⋃ b, ⋃ i, ⋃ k, range (c b i k)) ∧
      ∀ p ∉ ⋃ i, ⋃ k, range (c a i k),
        ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ k, range (c a i k))ᶜ p := fun a => by
    obtain ⟨B, hB, -, hBC, hmeet⟩ := Diag.exists_finite_meets_compl (hcover a) finite_empty
      disjoint_bot_left
    have hC : IsOpen (⋃ i, ⋃ k, range (c a i k))ᶜ :=
      (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite (hclosed a i)).isOpen_compl
    have hex : ∀ z : B, ∃ z' ∈ connectedComponentIn (⋃ i, ⋃ k, range (c a i k))ᶜ z.1,
        z' ∉ ⋃ b, ⋃ i, ⋃ k, range (c b i k) := fun z =>
      hdense.inter_open_nonempty _ hC.connectedComponentIn
        ⟨z.1, mem_connectedComponentIn (disjoint_left.1 hBC z.2)⟩
    choose m hm hmoff using hex
    have := hB.to_subtype
    refine ⟨range m, finite_range m, disjoint_left.2 (forall_mem_range.2 hmoff), fun p hp => ?_⟩
    obtain ⟨z, hz, hzp⟩ := hmeet p hp
    exact ⟨m ⟨z, hz⟩, mem_range_self _, connectedComponentIn_eq hzp ▸ hm ⟨z, hz⟩⟩
  choose Bs hBs hBsd hmeet using hpts
  have hB : (W ∪ ⋃ a, Bs a).Finite := hW.union (finite_iUnion hBs)
  have hBd : ∀ a i b j, Disjoint (W ∪ ⋃ e, Bs e)
      (⋃ k, (range ∘ c a i) k ∪ (range ∘ c b j) k) := by
    refine fun a i b j => (disjoint_union_left.2 ⟨hoff, disjoint_iUnion_left.2 hBsd⟩).mono_right
      (iUnion_subset fun k => union_subset ?_ ?_)
    · exact fun x hx => mem_iUnion.2 ⟨a, mem_iUnion₂.2 ⟨i, k, hx⟩⟩
    · exact fun x hx => mem_iUnion.2 ⟨b, mem_iUnion₂.2 ⟨j, k, hx⟩⟩
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := S)
  have hV : ∀ q : Σ a, Fin (n a), ∃ V : Set (SymmetricProductSpace S d),
      (∃ J, IsNearlySymmetric (range ∘ c q.1 q.2) (range ∘ c q.1 q.2) (W ∪ ⋃ e, Bs e) V g J) ∧
        Disjoint (closure V) (torus (range ∘ c q.1 q.2) ∪ torus (range ∘ c q.1 q.2)) := fun q =>
    exists_isNearlySymmetric_disjoint_closure (hclosed q.1 q.2) (hclosed q.1 q.2)
      (hc q.1 q.2).disjoint (hc q.1 q.2).disjoint hB (hBd _ _ _ _) g hg
  choose V hJ hVT using hV
  choose J hJ using hJ
  have hdata : ∀ q : Σ a, Fin (n a), IsNearlySymmetricData SymmetricProductSpace.mk
      (W ∪ ⋃ e, Bs e) (torus (range ∘ c q.1 q.2) ∪ torus (range ∘ c q.1 q.2)) (V q) g :=
    fun q => (hJ q).1.2.2
  have hcl : ∀ a i, Disjoint (closure (⋂ q, V q)) (torus (range ∘ c a i)) := fun a i =>
    (hVT ⟨a, i⟩).mono (closure_mono (iInter_subset V ⟨a, i⟩)) subset_union_left
  have hdiag : SymmetricProductSpace.mk '' {x : Fin d → S | ¬ Injective x} ⊆ ⋂ q, V q :=
    subset_iInter fun q => (hdata q).2.1
  exact ⟨W ∪ ⋃ a, Bs a, ⋂ q, V q, g, subset_union_left, fun a p hp =>
    (hmeet a p hp).imp fun z hz => ⟨Or.inr (mem_iUnion.2 ⟨a, hz.1⟩), hz.2⟩, hcl, _,
    fun a i b j => ⟨⟨hB, hBd a i b j, isOpen_iInter_of_finite fun q => (hdata q).1, hdiag,
      subset_iInter fun q => (hdata q).2.2.1, disjoint_union_right.2
        ⟨(hcl a i).mono_left subset_closure, (hcl b j).mono_left subset_closure⟩, hg⟩,
      ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag g⟩⟩

/-- **Data for polygons exist with given marked points**: finitely many points off all the circles
are marked points of some data. -/
theorem exists_multiAnalyticData_subset {W : Set D.Surface} (hW : W.Finite)
    (hoff : Disjoint W (⋃ i, ⋃ c, range (D.curve i c))) :
    ∃ Δ : MultiAnalyticData D, W ⊆ Δ.marked := by
  obtain ⟨B, V, g, hWB, hmeet, hcl, J, hJ⟩ := exists_common_data (fun _ : Unit => D.curve)
    (fun _ => D.isCurveFamily_curve) (fun _ => D.exists_preconnected_cover)
    ((finite_range D.w).union hW) (disjoint_iUnion_right.2 fun _ => disjoint_union_left.2
      ⟨disjoint_left.2 (forall_mem_range.2 fun m h => (mem_iUnion.1 h).elim (D.w_notMem m)),
        hoff⟩)
  exact ⟨⟨B, V, g, ⟨J, fun i j => hJ () i () j⟩, hmeet (),
    fun m => hWB (Or.inl (mem_range_self m)), hcl ()⟩, subset_union_right.trans hWB⟩

/-- **Data for polygons exist**: every multi-diagram has marked points, an open set `V` and a
Kähler form for which the complex structure of the symmetric product is nearly symmetric. -/
theorem nonempty_multiAnalyticData : Nonempty (MultiAnalyticData D) :=
  let ⟨Δ, _⟩ := D.exists_multiAnalyticData_subset finite_empty disjoint_bot_left
  ⟨Δ⟩

end FloerAnalysis.MultiDiagram
