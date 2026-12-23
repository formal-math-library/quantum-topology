/-
The parts of the boundary outside a region and the core of a band have no cut.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.Circle
import Canon.Bridge.Proofs.AnnulusLemma.SideLabels
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Manifold3.Retract
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Cover
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Cuts of the parts of the boundary

Let `X` be a compact three-manifold with boundary `B`, `R` a compact part of `B` inside an open
part `Rp` that is injective on fundamental groups, and `η` a band in `B` off `Rp` whose core has
infinite order. A cut for the trivial subgroup of the pieces over `B ∖ (R ∪ core)` takes one side
along each lift of the band and of a component of `Rp`, so it is induced by a cut of the pieces
over `B`. If these have only trivial cuts, so have the former.

Route: Scott-Swarup, almost invariant sets on the boundary planes, restricted to the complement of
an injective subsurface.

## Main results

* `AnnulusLemma.eq_empty_or_univ_of_family`: cuts with one side along each lift of a family.
* `AnnulusLemma.eq_empty_or_univ_of_band`: the cuts of the parts are trivial.
-/

open Set Topology Filter Function
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Classical

noncomputable section

namespace AnnulusLemma

open TorusTheorem (IsCut)

section Family

variable {M T : Type*} [TopologicalSpace M] [TopologicalSpace T] {p : T → M}
  (hp : Canon.IsUniversalCover p) (w₀ : T) {B D : Set M}
  {Z : Set (Canon.Piece (p w₀) D)} (hZ : IsCut (⊥ : Subgroup (FundamentalGroup M (p w₀))) Z)

include hp hZ in
/-- **A cut with one side along each lift of a family** that covers `B` outside `D` is induced
from the pieces over `B`, so it is trivial when the cuts there are. -/
theorem eq_empty_or_univ_of_family [LocallyPathConnectedSpace T] (hB : Canon.HasPlaneCharts B)
    (hDB : D ⊆ B) (hDo : IsOpen (Subtype.val ⁻¹' D : Set B)) {ι : Type*} (U : ι → Set M)
    (hUB : ∀ i, U i ⊆ B) (hUo : ∀ i, IsOpen (Subtype.val ⁻¹' U i : Set B))
    (hUc : ∀ i, IsPathConnected (U i)) (hUD : ∀ i, (U i ∩ D).Nonempty)
    (hcov : B ⊆ D ∪ ⋃ i, U i) (hdisj : ∀ i j, i ≠ j → U i ∩ U j ⊆ D)
    (hside : ∀ i, ∀ (t t' : T) (ht : p t ∈ D) (ht' : p t' ∈ D), JoinedIn (p ⁻¹' U i) t t' →
      (hp.pieceAt w₀ D t ht ∈ Z ↔ hp.pieceAt w₀ D t' ht' ∈ Z))
    (htriv : ∀ Z' : Set (Canon.Piece (p w₀) B),
      IsCut (⊥ : Subgroup (FundamentalGroup M (p w₀))) Z' → Z' = ∅ ∨ Z' = univ) :
    Z = ∅ ∨ Z = univ := by
  have cov := hp.isCoveringMap
  have := hB.locallyPathConnectedSpace
  have := ((cov.restrictPreimage B).isLocalHomeomorph).locallyPathConnectedSpace
  -- lifts of points of the family reach over `D`
  have hreach : ∀ i (z : T), p z ∈ U i → ∃ s, p s ∈ D ∧ JoinedIn (p ⁻¹' U i) z s := fun i z hz => by
    obtain ⟨y, hyU, hyD⟩ := hUD i
    obtain ⟨γ, hγ⟩ := (hUc i).joinedIn _ hz _ hyU
    set Γ := cov.liftPath γ z γ.source
    have hΓ : ∀ u, p (Γ u) = γ u := fun u => congrFun (cov.liftPath_lifts ..) u
    refine ⟨Γ 1, by rw [hΓ, γ.target]; exact hyD, ⟨⟨Γ, cov.liftPath_zero .., rfl⟩, fun u => ?_⟩⟩
    show p (Γ u) ∈ U i
    rw [hΓ]
    exact hγ u
  let lab : T → Prop := fun z => if h : p z ∈ D then hp.pieceAt w₀ D z h ∈ Z
    else ∃ i, ∃ s, ∃ hs : p s ∈ D, JoinedIn (p ⁻¹' U i) z s ∧ hp.pieceAt w₀ D s hs ∈ Z
  have hlab : ∀ (i : ι) (z s : T) (hs : p s ∈ D), JoinedIn (p ⁻¹' U i) z s →
      (lab z ↔ hp.pieceAt w₀ D s hs ∈ Z) := fun i z s hs hzs => by
    by_cases h : p z ∈ D
    · simp only [lab, dif_pos h]
      exact hside i z s h hs hzs
    · simp only [lab, dif_neg h]
      refine ⟨?_, fun hz => ⟨i, s, hs, hzs, hz⟩⟩
      rintro ⟨j, s', hs', hzs', hz⟩
      obtain rfl : j = i :=
        by_contra fun hji => h (hdisj j i hji ⟨hzs'.source_mem, hzs.source_mem⟩)
      exact (hside j s' s hs' hs (hzs'.symm.trans hzs)).1 hz
  -- the label is locally constant over `B`
  have hloc : ∀ a : p ⁻¹' B, ∀ᶠ b in 𝓝 a, (lab b.1 ↔ lab a.1) := by
    rintro ⟨z, hzB⟩
    have hc : Continuous fun b : p ⁻¹' B => (⟨p b.1, b.2⟩ : B) := by
      have := cov.continuous
      fun_prop
    by_cases h : p z ∈ D
    · obtain ⟨V, ⟨hV, hVc⟩, hVsub⟩ := (path_connected_basis (⟨z, hzB⟩ : p ⁻¹' B)).mem_iff.1
        ((hDo.preimage hc).mem_nhds h)
      filter_upwards [hV] with b hb
      have hbD : p b.1 ∈ D := hVsub hb
      obtain ⟨Γ, hΓ⟩ := hVc.joinedIn _ hb _ (mem_of_mem_nhds hV)
      simp only [lab, dif_pos hbD, dif_pos h]
      rw [(hp.pieceAt_eq_iff w₀ hbD h).2
        ⟨Γ.map continuous_subtype_val, fun u => hVsub (hΓ u)⟩]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 ((hcov hzB).resolve_left h)
      obtain ⟨V, ⟨hV, hVc⟩, hVsub⟩ := (path_connected_basis (⟨z, hzB⟩ : p ⁻¹' B)).mem_iff.1
        (((hUo i).preimage hc).mem_nhds hi)
      obtain ⟨s, hs, hzs⟩ := hreach i z hi
      filter_upwards [hV] with b hb
      obtain ⟨Γ, hΓ⟩ := hVc.joinedIn _ hb _ (mem_of_mem_nhds hV)
      exact (hlab i b.1 s hs (JoinedIn.trans
        ⟨Γ.map continuous_subtype_val, fun u => hVsub (hΓ u)⟩ hzs)).trans (hlab i z s hs hzs).symm
  have hconst : ∀ z z', JoinedIn (p ⁻¹' B) z z' → (lab z ↔ lab z') := by
    rintro z z' ⟨Γ, hΓ⟩
    let g : unitInterval → p ⁻¹' B := fun u => ⟨Γ u, hΓ u⟩
    have hcont : Continuous fun u => decide (lab (g u).1) := continuous_iff_continuousAt.2 fun u =>
      (continuousAt_const (y := decide (lab (g u).1))).congr
        (((Γ.continuous.subtype_mk hΓ).tendsto u).eventually (hloc (g u)) |>.mono
          fun _ h => (decide_eq_decide.2 h).symm)
    simpa [g] using decide_eq_decide.1
      (isPreconnected_univ.constant hcont.continuousOn (mem_univ 0) (mem_univ 1))
  have hsame : ∀ (t t' : T) (ht : p t ∈ D) (ht' : p t' ∈ D),
      hp.pieceAt w₀ B t (hDB ht) = hp.pieceAt w₀ B t' (hDB ht') →
      (hp.pieceAt w₀ D t ht ∈ Z ↔ hp.pieceAt w₀ D t' ht' ∈ Z) := fun t t' ht ht' he => by
    have := hconst t t' ((hp.pieceAt_eq_iff w₀ _ _).1 he)
    simpa only [lab, dif_pos ht, dif_pos ht'] using this
  have hrep : ∀ v : Canon.Piece (p w₀) B, ∃ (t : T) (ht : p t ∈ D),
      hp.pieceAt w₀ B t (hDB ht) = v := fun v => by
    obtain ⟨z, hz, rfl⟩ := hp.exists_pieceAt_eq w₀ v
    rcases hcov hz with h | h
    · exact ⟨z, h, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨s, hs, hzs⟩ := hreach i z hi
      exact ⟨s, hs, ((hp.pieceAt_eq_iff w₀ hz (hDB hs)).2
        (hzs.mono (preimage_mono (hUB i)))).symm⟩
  choose r hr hrv using hrep
  let Z' : Set (Canon.Piece (p w₀) B) := {v | hp.pieceAt w₀ D (r v) (hr v) ∈ Z}
  have hZ' : ∀ (t : T) (ht : p t ∈ D),
      hp.pieceAt w₀ B t (hDB ht) ∈ Z' ↔ hp.pieceAt w₀ D t ht ∈ Z := fun t ht =>
    hsame _ t _ ht (hrv _)
  have hmove : ∀ (g : FundamentalGroup M (p w₀)) (t : T) (ht : p t ∈ D),
      g • hp.pieceAt w₀ B t (hDB ht) ∈ Z' ↔ g • hp.pieceAt w₀ D t ht ∈ Z := fun g t ht => by
    obtain ⟨δ, rfl⟩ := hp.deckLoop_surjective w₀ g
    rw [← TorusTheorem.pieceAt_smul hp w₀ δ ht, ← TorusTheorem.pieceAt_smul hp w₀ δ (hDB ht)]
    exact hZ' _ _
  have hcut : IsCut (⊥ : Subgroup (FundamentalGroup M (p w₀))) Z' := by
    refine ⟨fun g hg v => ?_, fun v v' => ?_⟩
    · rw [Subgroup.mem_bot.1 hg, one_smul]
    · obtain ⟨F, hF⟩ := hZ.2 (hp.pieceAt w₀ D (r v) (hr v)) (hp.pieceAt w₀ D (r v') (hr v'))
      refine ⟨F, fun g hg => hF g fun he => hg ?_⟩
      rw [← hrv v, ← hrv v', hmove g _ (hr v), hmove g _ (hr v')]
      exact he
  rcases htriv Z' hcut with h | h
  · refine Or.inl (eq_empty_iff_forall_notMem.2 fun w hw => ?_)
    obtain ⟨t, ht, rfl⟩ := hp.exists_pieceAt_eq w₀ w
    exact notMem_empty _ (h.subset ((hZ' t ht).2 hw))
  · refine Or.inr (eq_univ_iff_forall.2 fun w => ?_)
    obtain ⟨t, ht, rfl⟩ := hp.exists_pieceAt_eq w₀ w
    exact (hZ' t ht).1 (h ▸ mem_univ _)

end Family

/-- A loop round the band `Circle × ℝ` at each height has infinite order, and the group of the
band is cyclic. -/
theorem exists_circle_loop (θ : Circle) (s : ℝ) :
    IsCyclic (FundamentalGroup (Circle × ℝ) (θ, s)) ∧ ∃ c : Path θ θ,
      ¬ IsOfFinOrder (FundamentalGroup.fromPath (qmk (c.prod (Path.refl s)))) := by
  let e : FundamentalGroup Circle θ ≃* (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected θ 1).trans
      Circle.fundamentalGroupEquivZMultiples
  let f : FundamentalGroup (Circle × ℝ) (θ, s) ≃*
      (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ :=
    (FundamentalGroup.fstMulEquiv θ s).trans e
  set τ : AddSubgroup.zmultiples (2 * Real.pi) := ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩
  refine ⟨⟨f.symm (MulOpposite.op (Multiplicative.ofAdd τ)), fun x => ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (f x).unop.toAdd.2
    refine ⟨n, f.injective ?_⟩
    show f (f.symm _ ^ n) = f x
    rw [map_zpow, MulEquiv.apply_symm_apply, ← MulOpposite.op_zpow, ← ofAdd_zsmul,
      ← MulOpposite.op_unop (f x)]
    exact congrArg MulOpposite.op
      (Multiplicative.toAdd.injective (Subtype.ext (by simpa [τ] using hn)))
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.toPath (e.symm (MulOpposite.op (Multiplicative.ofAdd τ))))
  refine ⟨c, fun hfin => ?_⟩
  have hf : f (FundamentalGroup.fromPath (qmk (c.prod (Path.refl s)))) =
      MulOpposite.op (Multiplicative.ofAdd τ) := by
    show e (FundamentalGroup.fstMulEquiv θ s _) = _
    rw [show FundamentalGroup.fstMulEquiv θ s (FundamentalGroup.fromPath (qmk (c.prod (Path.refl s))))
      = FundamentalGroup.fromPath (qmk c) from
        congrArg Prod.fst (FundamentalGroup.prodMulEquiv_mk_prod c (Path.refl s)), hc]
    exact e.apply_symm_apply _
  have h := f.toMonoidHom.isOfFinOrder hfin
  rw [MulEquiv.coe_toMonoidHom, hf] at h
  obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_zpow_eq_one.1 h
  rw [← MulOpposite.op_zpow, MulOpposite.op_eq_one_iff, ← ofAdd_zsmul, ofAdd_eq_one] at hn1
  have := congrArg Subtype.val hn1
  simp [τ, hn, Real.pi_ne_zero] at this

variable {X : Type} [TopologicalSpace X]

/-- A component of a subset is injective on fundamental groups where the subset is. -/
theorem injective_map_component {A : Set X} {a : X} (y : connectedComponentIn A a)
    (hinj : Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))
      ⟨y.1, connectedComponentIn_subset A a y.2⟩)) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn A a, X)) y) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  induction g using Path.Homotopic.Quotient.ind with | mk l =>
  let l' : Path (⟨y.1, connectedComponentIn_subset A a y.2⟩ : A) ⟨y.1, _⟩ :=
    l.map (continuous_inclusion (connectedComponentIn_subset A a))
  have hl : FundamentalGroup.fromPath (qmk l') = 1 := hinj (by rw [map_one]; exact hg)
  obtain ⟨F⟩ : l'.Homotopic (Path.refl _) := Quotient.exact hl
  have hF : range (fun z => (F z : X)) ⊆ connectedComponentIn A a := by
    refine Subset.trans ?_ (connectedComponentIn_eq y.2).ge
    exact (isPreconnected_range (continuous_subtype_val.comp F.continuous)
      ).subset_connectedComponentIn ⟨(1, 0), by simp⟩ (range_subset_iff.2 fun z => (F z).2)
  refine Quotient.sound ⟨⟨⟨⟨fun z => ⟨F z, hF (mem_range_self z)⟩, by fun_prop⟩,
    fun t => Subtype.ext ?_, fun t => Subtype.ext ?_⟩, fun t z hz => Subtype.ext ?_⟩⟩
  · simp [l']
  · simp
  · rcases hz with rfl | rfl <;> simp [l']

/-- **The parts have no cut**: when the cuts for the trivial subgroup of the pieces over the
boundary are trivial, so are those of the pieces over the boundary outside `R` and the core of the
band. -/
theorem eq_empty_or_univ_of_band [CompactSpace X] [ConnectedSpace X]
    (hX : Canon.IsTopologicalManifoldWithBoundary 3 X) (η : Circle × ℝ → X) (hη : IsEmbedding η)
    (hηB : range η ⊆ Canon.manifoldBoundary 3 X)
    (hηo : IsOpen (Subtype.val ⁻¹' range η : Set (Canon.manifoldBoundary 3 X)))
    (hηinj : Injective (FundamentalGroup.map (⟨η, hη.continuous⟩ : C(Circle × ℝ, X)) (1, 0)))
    {R Rp D : Set X} (hD : D = Canon.manifoldBoundary 3 X \ (R ∪ η '' {z | z.2 = 0}))
    (hRc : IsCompact R) (hRRp : R ⊆ Rp) (hRpB : Rp ⊆ Canon.manifoldBoundary 3 X)
    (hRpo : IsOpen (Subtype.val ⁻¹' Rp : Set (Canon.manifoldBoundary 3 X)))
    (hdisj : Disjoint (range η) Rp)
    (hinj : ∀ y : Rp, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Rp, X)) y))
    (hmeet : ∀ y ∈ Rp, (connectedComponentIn Rp y ∩ D).Nonempty)
    (hloop : HasInfiniteLoops (Rp ∩ D))
    (hloc : ∀ x ∈ R, ∀ O : Set X, IsOpen O → x ∈ O → ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧
      ∀ y ∈ N ∩ D, ∀ z ∈ N ∩ D, JoinedIn (O ∩ D) y z)
    {x₀ : X} (htriv : ∀ S : Set (Canon.Piece x₀ (Canon.manifoldBoundary 3 X)),
      IsCut (⊥ : Subgroup (FundamentalGroup X x₀)) S → S = ∅ ∨ S = univ)
    (S : Set (Canon.Piece x₀ D)) (hS : IsCut (⊥ : Subgroup (FundamentalGroup X x₀)) S) :
    S = ∅ ∨ S = univ := by
  have := hX.t2Space
  have := hX.secondCountable
  let _ : ChartedSpace (EuclideanHalfSpace 3) X :=
    { atlas := range fun x => (hX.exists_chart x).choose
      chartAt := fun x => (hX.exists_chart x).choose
      mem_chart_source := fun x => (hX.exists_chart x).choose_spec
      chart_mem_atlas := mem_range_self }
  obtain ⟨T, _, p, hcov, hrange, hsc, _⟩ := Canon.SphereTheorem.exists_cover x₀
  have hsurj : Surjective p := range_eq_univ.1
    (hrange.trans (PreconnectedSpace.connectedComponent_eq_univ x₀))
  have hp : Canon.IsUniversalCover p := ⟨hcov, hsurj, hsc⟩
  obtain ⟨w₀, rfl⟩ := hsurj x₀
  set B := Canon.manifoldBoundary 3 X
  have hBP : Canon.HasPlaneCharts B := Canon.DehnLemma.hasPlaneCharts_manifoldBoundary hX
  have hBc : IsClosed B := Canon.isClosed_manifoldBoundary
  have hDB : D ⊆ B := hD ▸ sdiff_subset
  have hDo : IsOpen (Subtype.val ⁻¹' D : Set B) := by
    have hcore : IsCompact (η '' {z | z.2 = 0}) := by
      have : ({z | z.2 = 0} : Set (Circle × ℝ)) = univ ×ˢ {0} := by ext z; simp
      rw [this]
      exact (isCompact_univ.prod isCompact_singleton).image hη.continuous
    have : (Subtype.val ⁻¹' D : Set B) = (Subtype.val ⁻¹' (R ∪ η '' {z | z.2 = 0}))ᶜ := by
      ext b; simp [hD]
    rw [this]
    exact ((hRc.union hcore).isClosed.preimage continuous_subtype_val).isOpen_compl
  have hηD : ∀ θ s, s ≠ 0 → η (θ, s) ∈ D := fun θ s hs => by
    rw [hD]
    refine ⟨hηB (mem_range_self _), ?_⟩
    rintro (hR | ⟨z, hz, he⟩)
    · exact hdisj.le_bot ⟨mem_range_self _, hRRp hR⟩
    · exact hs (by simpa [hη.injective he] using hz)
  let η' : C(Circle × ℝ, X) := ⟨η, hη.continuous⟩
  have hηinj' : ∀ z, Injective (FundamentalGroup.map η' z) := fun z =>
    FundamentalGroup.map_injective_of_path η' (PathConnectedSpace.somePath (1, 0) z) hηinj
  have hcyc : ∀ y : range η, IsCyclic (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(range η, X)) y).range := by
    intro y
    obtain ⟨z, rfl⟩ := hη.toHomeomorph.surjective y
    have := (exists_circle_loop z.1 z.2).1
    let φ : C(Circle × ℝ, range η) := hη.toHomeomorph
    have hsur : Surjective (FundamentalGroup.map φ z) :=
      (Canon.bijective_fundamentalGroup_map_homeomorph hη.toHomeomorph z).2
    have : IsCyclic (FundamentalGroup (range η) (hη.toHomeomorph z)) :=
      isCyclic_of_surjective _ hsur
    exact isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  have hηloop : HasInfiniteLoops (range η ∩ D) := by
    rintro _ ⟨⟨⟨θ, s⟩, rfl⟩, hy⟩
    have hs : s ≠ 0 := fun hs0 => (hD ▸ hy).2 (Or.inr ⟨(θ, s), hs0, rfl⟩)
    obtain ⟨c, hc⟩ := (exists_circle_loop θ s).2
    refine ⟨(c.prod (Path.refl s)).map hη.continuous,
      fun u => ⟨mem_range_self _, hηD _ _ hs⟩, fun hfin => hc ?_⟩
    exact (hηinj' (θ, s)).isOfFinOrder_iff.1 hfin
  let U : Option X → Set X := fun o => o.elim (range η) (connectedComponentIn Rp)
  let ι := {o : Option X // (U o).Nonempty}
  have hlc : LocallyPathConnectedSpace B := hBP.locallyPathConnectedSpace
  have hRp : LocallyPathConnectedSpace Rp := by
    have : IsOpenEmbedding (inclusion hRpB) := ⟨IsEmbedding.inclusion hRpB, by rwa [range_inclusion]⟩
    exact (hasPlaneCharts_of_isLocalHomeomorph hBP this.isLocalHomeomorph).locallyPathConnectedSpace
  have hCo : ∀ y ∈ Rp, IsOpen (Subtype.val ⁻¹' connectedComponentIn Rp y : Set B) ∧
      IsPathConnected (connectedComponentIn Rp y) := fun y hy => by
    have hC : connectedComponentIn Rp y = Subtype.val '' connectedComponent (⟨y, hy⟩ : Rp) :=
      connectedComponentIn_eq_image hy
    refine ⟨?_, hC ▸ ?_⟩
    · have he : (Subtype.val ⁻¹' connectedComponentIn Rp y : Set B) =
          inclusion hRpB '' connectedComponent (⟨y, hy⟩ : Rp) := by
        ext b
        simp only [hC, mem_preimage, mem_image, Subtype.ext_iff]
      rw [he]
      exact (IsOpenEmbedding.mk (IsEmbedding.inclusion hRpB)
        (by rwa [range_inclusion])).isOpenMap _ isOpen_connectedComponent
    · rw [← pathComponent_eq_connectedComponent]
      exact isPathConnected_pathComponent.image continuous_subtype_val
  have hU : ∀ i : ι, U i.1 ⊆ B ∧ IsOpen (Subtype.val ⁻¹' U i.1 : Set B) ∧
      IsPathConnected (U i.1) ∧ (U i.1 ∩ D).Nonempty := by
    rintro ⟨_ | y, hne⟩
    · exact ⟨hηB, hηo, isPathConnected_range hη.continuous,
        η (1, 1), mem_range_self _, hηD 1 1 one_ne_zero⟩
    · have hy : y ∈ Rp := connectedComponentIn_nonempty_iff.1 hne
      exact ⟨(connectedComponentIn_subset Rp y).trans hRpB, (hCo y hy).1, (hCo y hy).2, hmeet y hy⟩
  -- one index for each lift of a component
  refine eq_empty_or_univ_of_family hp w₀ hS hBP hDB hDo
    (fun i : Set.range (fun i : ι => U i.1) => i.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ htriv
  · rintro ⟨_, i, rfl⟩; exact (hU i).1
  · rintro ⟨_, i, rfl⟩; exact (hU i).2.1
  · rintro ⟨_, i, rfl⟩; exact (hU i).2.2.1
  · rintro ⟨_, i, rfl⟩; exact (hU i).2.2.2
  · intro z hz
    by_cases h : z ∈ D
    · exact Or.inl h
    · refine Or.inr (mem_iUnion.2 ?_)
      have hz' : z ∈ R ∪ η '' {z | z.2 = 0} := by_contra fun h' => h (hD ▸ ⟨hz, h'⟩)
      rcases hz' with hR | hc
      · exact ⟨⟨_, ⟨some z, z, mem_connectedComponentIn (hRRp hR)⟩, rfl⟩,
          mem_connectedComponentIn (hRRp hR)⟩
      · exact ⟨⟨_, ⟨none, η (1, 0), mem_range_self _⟩, rfl⟩, image_subset_range _ _ hc⟩
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hij z ⟨hzi, hzj⟩
    exfalso
    obtain ⟨_ | a, _⟩ := i <;> obtain ⟨_ | b, _⟩ := j
    · exact hij rfl
    · exact hdisj.le_bot ⟨hzi, connectedComponentIn_subset _ _ hzj⟩
    · exact hdisj.le_bot ⟨hzj, connectedComponentIn_subset _ _ hzi⟩
    · exact hij (Subtype.ext ((connectedComponentIn_eq hzi).trans (connectedComponentIn_eq hzj).symm))
  · rintro ⟨_, i, rfl⟩ t t' ht ht' hj
    obtain ⟨_ | a, _⟩ := i
    · exact mem_iff_of_isCyclic hp w₀ hS hcyc hηloop ht ht' hj
    · have ha : a ∈ Rp := connectedComponentIn_nonempty_iff.1 ⟨_, hj.source_mem⟩
      set C := connectedComponentIn Rp a
      have hCsub : C ⊆ Rp := connectedComponentIn_subset Rp a
      have hRC : IsCompact (R ∩ C) := by
        have hcl : IsClosed (Subtype.val ⁻¹' C : Set Rp) := by
          simp only [C, connectedComponentIn_eq_image ha, Subtype.val_injective.preimage_image]
          exact isClosed_connectedComponent
        obtain ⟨K, hK, hKC⟩ := isClosed_induced_iff.1 hcl
        have : R ∩ C = R ∩ K := Set.ext fun z => and_congr_right fun hz =>
          (Set.ext_iff.1 hKC ⟨z, hRRp hz⟩).symm
        rw [this]
        exact hRc.inter_right hK
      refine mem_iff_of_injective hp w₀ hS hBP hBc hRC inter_subset_right (hCsub.trans hRpB)
        (hCo a ha).1 (hCo a ha).2 (fun y => injective_map_component y (hinj _)) ?_ hDo
        (fun x hx => hloc x hx.1) ?_ ht ht' hj
      · intro z hz
        by_cases hR : z ∈ R
        · exact Or.inl ⟨hR, hz⟩
        · refine Or.inr (hD ▸ ⟨hRpB (hCsub hz), ?_⟩)
          rintro (h | h)
          · exact hR h
          · exact hdisj.le_bot ⟨image_subset_range _ _ h, hCsub hz⟩
      · rintro y ⟨hyC, hyD⟩
        obtain ⟨γ, hγ, hinf⟩ := hloop y ⟨hCsub hyC, hyD⟩
        refine ⟨γ, fun u => ⟨?_, (hγ u).2⟩, hinf⟩
        rw [show C = connectedComponentIn Rp y from connectedComponentIn_eq hyC]
        exact (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
          (range_subset_iff.2 fun v => (hγ v).1) (mem_range_self u)

end AnnulusLemma

end
