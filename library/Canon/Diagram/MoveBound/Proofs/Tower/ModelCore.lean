/-
The piece is homeomorphic to its truncated model, homotopically to every straight map.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CoreComparison
import Canon.Lemmas.LowDimensionalTopology.Tower.CuspFlow
import Canon.Lemmas.LowDimensionalTopology.Tower.CuspRescale
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Lemmas.LowDimensionalTopology.Tower.StraightHomotopy
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.Endgame.DeepCusps
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.CollarRestriction

/-!
# The piece and its model

Let a compact polyhedral manifold in space have torus frontier and a complete structure on its
interior with cusp coordinates, and let the group of the structure have a developed complex of
orbits whose cusp links are tori.  Off the cusps the complex is the interior, so the piece and the
truncated model are two compactifications of it by collared tori.  Hence they are homeomorphic by
a map `Ψ` that is the squeeze on a compact set containing a pushed copy of the piece; straight
homotopies then make every map of the piece into the model with an equivariant lift homotopic
to `Ψ`.

## Main results

* `LowDimensionalTopology.Tower.exists_boundaryCollars`, `LowDimensionalTopology.Tower.exists_interiorPush`.
* `LowDimensionalTopology.Tower.IsDeveloped.exists_modelHomeomorph`: the complex off the cusps is the orbit
  space.
* `LowDimensionalTopology.Tower.exists_homeomorph_truncatedModel`: the piece and its model.
-/

noncomputable section

open Set Function Topology Hyperbolic TopManifold
open scoped MatrixGroups Classical unitInterval

namespace LowDimensionalTopology.Tower

variable {P : Set (EuclideanSpace ℝ (Fin 3))}

/-- The boundary tori of a piece have disjoint collars. -/
theorem exists_boundaryCollars [CompactSpace P] (hman : IsTopologicalManifold 3 P)
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle)) :
    ∃ (κ : Type) (_ : Finite κ) (col : κ → Canon.Torus × Ico (0 : ℝ) 1 → P),
      (∀ l, IsOpenEmbedding (col l)) ∧
      (Pairwise fun l l' => Disjoint (range (col l)) (range (col l'))) ∧
      univ \ boundary 3 P = (⋃ l, range fun z => col l (z, ⟨0, left_mem_Ico.2 one_pos⟩))ᶜ := by
  obtain ⟨k, hk, hk0, -, hop⟩ := exists_boundaryCollar hman
  have := hman.t2Space
  have hB : IsClosed (boundary 3 P) :=
    isClosed_boundary_of_forall_exists_chart fun x => hman.exists_halfSpace_chart x
  have : CompactSpace (boundary 3 P) := isCompact_iff_compactSpace.1 hB.isCompact
  have hchart : ∀ y : boundary 3 P,
      ∃ Φ : OpenPartialHomeomorph (boundary 3 P) (EuclideanSpace ℝ (Fin 2)), y ∈ Φ.source := by
    intro y
    exact exists_chart_boundary y
  choose Φ hΦ using hchart
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (boundary 3 P) :=
    { atlas := range Φ, chartAt := Φ, mem_chart_source := hΦ,
      chart_mem_atlas := mem_range_self }
  have : LocallyConnectedSpace (boundary 3 P) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : Finite (ConnectedComponents (boundary 3 P)) := finite_of_compact_of_discrete
  have hθ : ∀ l : ConnectedComponents (boundary 3 P),
      Nonempty (Canon.Torus ≃ₜ (ConnectedComponents.mk ⁻¹' {l} : Set (boundary 3 P))) := by
    intro l
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe l
    let e : boundary 3 P → EuclideanSpace ℝ (Fin 3) := fun z => z.1.1
    have he : IsEmbedding e := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hrange : range e = frontier P := by
      have hb : Subtype.val '' boundary 3 P = frontier P := by
        rw [boundary_eq_preimage_frontier hman, Subtype.image_preimage_coe, inter_eq_right]
        exact (isCompact_iff_compactSpace.2 ‹CompactSpace P›).isClosed.frontier_subset
      rw [← hb, show e = Subtype.val ∘ Subtype.val from rfl, range_comp, Subtype.range_coe]
    have himage : e '' connectedComponent y = connectedComponentIn (frontier P) (e y) := by
      let u : boundary 3 P ≃ₜ frontier P := he.toHomeomorph.trans (Homeomorph.setCongr hrange)
      rw [connectedComponentIn_eq_image (hrange ▸ mem_range_self y),
        show (⟨e y, hrange ▸ mem_range_self y⟩ : frontier P) = u y from rfl,
        ← connectedComponentIn_univ (u y), ← image_univ_of_surjective u.surjective,
        ← u.image_connectedComponentIn (mem_univ y), connectedComponentIn_univ, image_image]
      rfl
    obtain ⟨t⟩ := htor (e y) (hrange ▸ mem_range_self y)
    exact ⟨t.symm.trans ((Homeomorph.setCongr himage.symm).trans ((Homeomorph.setCongr
      connectedComponents_preimage_singleton).trans (he.homeomorphImage _)).symm)⟩
  let θ := fun l => (hθ l).some
  have hopen : ∀ l : ConnectedComponents (boundary 3 P),
      IsOpen (ConnectedComponents.mk ⁻¹' {l} : Set (boundary 3 P)) := fun l =>
    (isOpen_discrete _).preimage ConnectedComponents.continuous_coe
  let inc : Ico (0 : ℝ) 1 → I := fun s => ⟨s, s.2.1, s.2.2.le⟩
  have hkemb : IsOpenEmbedding fun p : boundary 3 P × Ico (0 : ℝ) 1 => k (p.1, inc p.2) := by
    have hinc : IsEmbedding inc :=
      (IsEmbedding.subtypeVal.of_comp_iff (f := inc)).1 IsEmbedding.subtypeVal
    refine ⟨hk.isEmbedding.comp (IsEmbedding.id.prodMap hinc), ?_⟩
    convert hop using 1
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p.1, inc p.2), p.2.2.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, p.2.2.1, hp⟩), rfl⟩
  refine ⟨_, inferInstance, fun l p => k ((θ l p.1).1, inc p.2), fun l => ?_, ?_, ?_⟩
  · exact hkemb.comp (((hopen l).isOpenEmbedding_subtypeVal.comp (θ l).isOpenEmbedding).prodMap
      IsOpenEmbedding.id)
  · intro l l' hll'
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
    have h1 : (θ l' p'.1).1 = (θ l p.1).1 := congrArg Prod.fst (hk.injective hp')
    exact hll' ((θ l p.1).2.symm.trans
      ((congrArg ConnectedComponents.mk h1.symm).trans (θ l' p'.1).2))
  · have h0 : inc ⟨0, left_mem_Ico.2 one_pos⟩ = 0 := Subtype.ext rfl
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_compl_iff, mem_iUnion, mem_range, not_exists]
    constructor
    · intro hx l z hz
      rw [h0, hk0] at hz
      exact hx (hz ▸ (θ l z).1.2)
    · intro hx hxb
      refine hx (ConnectedComponents.mk ⟨x, hxb⟩) ((θ _).symm ⟨⟨x, hxb⟩, rfl⟩) ?_
      rw [h0, hk0, (θ _).apply_symm_apply]

/-- A compact manifold is pushed into its interior, homotopically to the identity. -/
theorem exists_interiorPush [CompactSpace P] (hman : IsTopologicalManifold 3 P) :
    ∃ i : C(P, (univ \ boundary 3 P : Set P)),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(_, P)).comp i).Homotopic
        (ContinuousMap.id P) := by
  obtain ⟨k, hk, hk0, hkb, hop⟩ := exists_boundaryCollar hman
  let φ : C(I × I, I) := ⟨fun p => ⟨(p.1 : ℝ) + p.2 * (1 - p.1) / 2, by
    constructor
    · have := mul_nonneg p.2.2.1 (sub_nonneg.2 p.1.2.2)
      linarith [p.1.2.1]
    · have := mul_le_mul_of_nonneg_right p.2.2.2 (sub_nonneg.2 p.1.2.2)
      linarith [p.1.2.2]⟩, by fun_prop⟩
  obtain ⟨G, hG, hGout⟩ := exists_collarPush_map hk hop φ fun s => Subtype.ext (by simp [φ])
  have hint : ∀ x, G (x, 1) ∉ boundary 3 P := by
    intro x
    by_cases hx : x ∈ range k
    · obtain ⟨⟨y, τ⟩, rfl⟩ := hx
      rw [hG]
      intro hb
      have h0 := congrArg Subtype.val (hkb _ _ hb)
      have h1 : (τ : ℝ) + 1 * (1 - τ) / 2 = 0 := h0
      linarith [τ.2.1]
    · rw [hGout x hx]
      exact fun hb => hx ⟨(⟨x, hb⟩, 0), hk0 _⟩
  refine ⟨⟨fun x => ⟨G (x, 1), trivial, hint x⟩,
    (G.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩, ⟨⟨
      ⟨fun p => G (p.2, unitInterval.symm p.1), G.continuous.comp (by fun_prop)⟩,
      fun x => ?_, fun x => ?_⟩⟩⟩
  · show G (x, unitInterval.symm 0) = G (x, 1)
    rw [unitInterval.symm_zero]
  · show G (x, unitInterval.symm 1) = x
    rw [unitInterval.symm_one]
    by_cases hx : x ∈ range k
    · obtain ⟨⟨y, τ⟩, rfl⟩ := hx
      rw [hG]
      exact congrArg (fun τ' => k (y, τ')) (Subtype.ext (by simp [φ]))
    · exact hGout x hx 0

section Model

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : S.Γ →* (V ≃L[ℝ] V)}
  {B : S.Γ → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future C : Set V} {q : Set S.Γ → V}
  [Fintype (ChainOrbit (labels B '' C))]

/-- The cusp vertices of the complex of orbits. -/
def cuspVertices (L : Set (Set S.Γ)) [Fintype (ChainOrbit L)] : Finset (ChainOrbit L) :=
  Finset.univ.filter IsCuspVertex

/-- The truncated model is the truncation at the cusp weight one half. -/
theorem truncatedModel_eq {L : Set (Set S.Γ)} [Fintype (ChainOrbit L)] (hL : IsLabelFamily L) :
    truncatedModel L = truncatedAt (chainComplex L) (cuspVertices L) (1 / 2) := by
  ext y
  refine and_congr_right fun hy => Iff.trans ?_ (cuspWeight_le_iff ?_ (by norm_num) hy).symm
  · simp [cuspVertices]
  · exact fun s hs v hv w hw hv' hw' => hL.eq_of_isCuspVertex hs hv hw
      (Finset.mem_filter.1 hv').2 (Finset.mem_filter.1 hw').2

/-- **The complex off the cusps is the orbit space.** -/
theorem IsDeveloped.exists_modelHomeomorph (h : IsDeveloped ρ B τ future C q)
    (θ : UpperHalfSpace ≃ₜ coneSlice τ future)
    (hθ : ∀ (γ : S.Γ) x, (θ (γ.1 x)).1 = actOnSlice ρ τ γ (θ x).1) :
    ∃ Φ₀ : X ≃ₜ offCusps (chainComplex (labels B '' C)) (cuspVertices (labels B '' C)),
      ∀ x, (Φ₀ (S.proj x)).1 = developedPoint B τ C q (θ x).1 := by
  set K := chainComplex (labels B '' C)
  set A := cuspVertices (labels B '' C)
  have hA : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v ∈ A → w ∈ A → v = w := fun s hs v hv w hw hv' hw' =>
    h.family.eq_of_isCuspVertex hs hv hw (Finset.mem_filter.1 hv').2 (Finset.mem_filter.1 hw').2
  have hmem : ∀ x : coneSlice τ future, x.1 ∈ C := fun x => h.mem_of_future _ x.2.1 x.2.2
  have hoff : ∀ x : coneSlice τ future, developedPoint B τ C q x.1 ∈ offCusps K A := by
    intro x
    have hK : developedPoint B τ C q x.1 ∈ K.stdRealization :=
      (h.markWeight_spec (hmem x)).1.modelPoint_mem
    refine ⟨hK, ?_⟩
    show cuspWeight A (developedPoint B τ C q x.1) < 1
    by_cases hex : ∃ v ∈ A, 0 < developedPoint B τ C q x.1 v
    · obtain ⟨v, hv, hpos⟩ := hex
      rw [cuspWeight_eq hA hK hv hpos]
      obtain ⟨D, -, hDi, he⟩ := h.exists_starWeight_of_developedPoint (hmem x)
        (Finset.mem_filter.1 hv).2 hpos.ne'
      rw [he, starWeight_eq]
      refine max_lt one_pos ?_
      have := outerBound_nonneg (S := (markWeight B τ C q x.1).support)
        (w := markWeight B τ C q x.1) (c := {D})
      linarith [h.weight_lt_one (hmem x) x.2.1 hDi]
    · push Not at hex
      exact (Finset.sum_nonpos hex).trans_lt one_pos
  let F : UpperHalfSpace → offCusps K A := fun p => ⟨_, hoff (θ p)⟩
  have hFc : Continuous F := ((h.continuousOn_developedPoint.comp_continuous
    (continuous_subtype_val.comp θ.continuous)
    fun p => ⟨hmem _, (θ p).2.1⟩)).subtype_mk _
  have hFiff : ∀ a b, F a = F b ↔ S.proj a = S.proj b := by
    intro a b
    rw [Subtype.ext_iff, S.proj_eq_iff_exists_mem]
    refine (h.developedPoint_eq_iff (hmem _) (hmem _)).trans
      ⟨fun ⟨γ, hγ⟩ => ⟨γ.1, γ.2, θ.injective (Subtype.ext ((hθ γ a).trans hγ))⟩,
        fun ⟨γ, hγ, hab⟩ => ⟨⟨γ, hγ⟩, by rw [← hθ, hab]⟩⟩
  have hsurj : Surjective S.proj := fun x => ⟨(S.homeomorph x).out, by
    simp [CompleteStructure.proj]⟩
  choose sec hsec using hsurj
  let Φf : X → offCusps K A := fun x => F (sec x)
  have hΦf : ∀ p, Φf (S.proj p) = F p := fun p => (hFiff _ _).2 (hsec _)
  have hquot : IsOpenQuotientMap S.proj :=
    ⟨fun x => ⟨sec x, hsec x⟩, S.proj_continuous, S.isOpenMap_proj_covering⟩
  have hΦc : Continuous Φf := hquot.isQuotientMap.continuous_iff.2 (by
    rw [show Φf ∘ S.proj = F from funext hΦf]; exact hFc)
  have hbij : Bijective Φf := by
    refine ⟨fun x y hxy => by rw [← hsec x, ← hsec y]; exact (hFiff _ _).1 hxy, fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := h.exists_developedPoint_eq y.2.1
    have hxf : x ∈ future := by
      by_contra hxf
      obtain ⟨v, hv, h1⟩ := h.developedPoint_cusp hx hxf
      have hlt : cuspWeight A y.1 < 1 := y.2.2
      rw [← hxy, cuspWeight_eq hA (show developedPoint B τ C q x ∈ K.stdRealization from
        (h.markWeight_spec hx).1.modelPoint_mem)
        (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩) (h1 ▸ one_pos)] at hlt
      linarith
    refine ⟨S.proj (θ.symm ⟨x, hxf, h.time_eq x hx⟩), Subtype.ext ?_⟩
    rw [hΦf]
    show developedPoint B τ C q (θ (θ.symm _)).1 = y.1
    rw [θ.apply_symm_apply]
    exact hxy
  have hclosed : IsClosedMap Φf := by
    intro s hs
    obtain ⟨t, ht, hts⟩ := isClosed_induced_iff.1
      ((hs.preimage S.proj_continuous).preimage θ.symm.continuous)
    set cell := {x ∈ C | (1 : S.Γ) ∈ labels B x}
    have himg : IsClosed (developedPoint B τ C q '' (cell ∩ t)) :=
      (((h.isCompact_cell 1).inter_right ht).image_of_continuousOn
        ((h.continuousOn_developedPoint_cell 1).mono inter_subset_left)).isClosed
    convert himg.preimage (continuous_subtype_val (p := (· ∈ offCusps K A))) using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨g, hg⟩ := (h.labelSpace.finite_labels (θ (sec x)).2.1).2
      set p' : UpperHalfSpace := (g⁻¹ : S.Γ).1 (sec x)
      have hproj : S.proj p' = x :=
        (S.proj_apply_of_mem (g⁻¹ : S.Γ).2 _).trans (hsec x)
      have hval : (θ p').1 = actOnSlice ρ τ g⁻¹ (θ (sec x)).1 := hθ _ _
      refine ⟨(θ p').1, ⟨⟨hmem _, ?_⟩, ?_⟩,
        congrArg Subtype.val ((hΦf p').symm.trans (congrArg Φf hproj))⟩
      · have hf := h.labelSpace.map_future g⁻¹ _ (θ (sec x)).2.1
        have hne : (θ (sec x)).1 ≠ 0 := fun h0 => by simpa [h0] using (θ (sec x)).2.2
        have hpos : 0 < τ (ρ g⁻¹ (θ (sec x)).1) := h.labelSpace.time_pos _
          (_root_.subset_closure hf)
          fun h0 => hne ((ρ g⁻¹).map_eq_zero_iff.1 h0)
        rw [hval, actOnSlice, labels_smul (inv_pos.2 hpos), h.labelSpace.labels_map,
          mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul, mul_one]
        exact hg
      · have : θ p' ∈ θ.symm ⁻¹' (S.proj ⁻¹' s) := by
          show S.proj (θ.symm (θ p')) ∈ s
          rw [θ.symm_apply_apply, hproj]
          exact hx
        rw [← hts] at this
        exact this
    · rintro ⟨x, ⟨⟨hxC, -⟩, hxt⟩, hxy⟩
      have hxf : x ∈ future := by
        by_contra hxf
        obtain ⟨v, hv, h1⟩ := h.developedPoint_cusp hxC hxf
        have hlt : cuspWeight A y.1 < 1 := y.2.2
        rw [← hxy, cuspWeight_eq hA (show developedPoint B τ C q x ∈ K.stdRealization from
          (h.markWeight_spec hxC).1.modelPoint_mem)
          (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩) (h1 ▸ one_pos)] at hlt
        linarith
      let z : coneSlice τ future := ⟨x, hxf, h.time_eq x hxC⟩
      have hz : z ∈ θ.symm ⁻¹' (S.proj ⁻¹' s) := hts ▸ hxt
      refine ⟨S.proj (θ.symm z), hz, Subtype.ext ?_⟩
      rw [hΦf]
      show developedPoint B τ C q (θ (θ.symm z)).1 = y.1
      rw [θ.apply_symm_apply]
      exact hxy
  exact ⟨(Equiv.ofBijective Φf hbij).toHomeomorphOfContinuousClosed hΦc hclosed,
    fun x => congrArg Subtype.val (hΦf x)⟩

end Model

/-- **The piece and its model.**  A piece with a complete structure on its interior with cusp
coordinates and a developed complex of orbits with torus links is homeomorphic to the truncated
model, carrying the frontier to the cusp weight one half, and every map into the model with a lift
to the cone that commutes with the group is homotopic to this homeomorphism. -/
theorem exists_homeomorph_truncatedModel [CompactSpace P] (hman : IsTopologicalManifold 3 P)
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    {S : CompleteStructure (univ \ boundary 3 P : Set P)} {k : ℕ} {g : Fin k → SL(2, ℂ)}
    {α β : Fin k → ℂ} {m l : Fin k → S.Γ} (hc : S.IsCuspCoordinates m l g α β)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : S.Γ →* (V ≃L[ℝ] V)}
    {B : S.Γ → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future C : Set V} {q : Set S.Γ → V}
    [Fintype (ChainOrbit (labels B '' C))] (h : IsDeveloped ρ B τ future C q)
    (θ : UpperHalfSpace ≃ₜ coneSlice τ future)
    (hθ : ∀ (γ : S.Γ) x, (θ (γ.1 x)).1 = actOnSlice ρ τ γ (θ x).1)
    (hlink : ∀ v : ChainOrbit (labels B '' C), IsCuspVertex v →
      Nonempty (Canon.Torus ≃ₜ cuspLink (chainComplex (labels B '' C)) v (1 / 2))) :
    ∃ Ψ : P ≃ₜ truncatedModel (labels B '' C),
      Ψ '' (Subtype.val ⁻¹' frontier P) = {y | ∃ v, IsCuspVertex v ∧ y.1 v = 1 / 2} ∧
      ∀ c : C(P, truncatedModel (labels B '' C)),
        (∃ lift : C(UpperHalfSpace, coneSlice τ future),
          (∀ (γ : S.Γ) x, (lift (γ.1 x)).1 = actOnSlice ρ τ γ (lift x).1) ∧
          ∀ x, developedPoint B τ C q (lift x).1 = (c (S.proj x).1).1) →
        c.Homotopic Ψ := by
  set K := chainComplex (labels B '' C)
  set A := cuspVertices (labels B '' C)
  have hA : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v ∈ A → w ∈ A → v = w := fun s hs v hv w hw hv' hw' =>
    h.family.eq_of_isCuspVertex hs hv hw (Finset.mem_filter.1 hv').2 (Finset.mem_filter.1 hw').2
  have hmemA : ∀ {v}, v ∈ A ↔ IsCuspVertex v := by simp [A, cuspVertices]
  have hb : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have heq : truncatedModel (labels B '' C) = truncatedAt K A (1 / 2) := truncatedModel_eq h.family
  obtain ⟨Φ₀, hΦ₀⟩ := h.exists_modelHomeomorph θ hθ
  obtain ⟨sq, hsq, hsqr, hsqv⟩ := exists_squeeze (K := K) (A := A) hb
  obtain ⟨r, hr, hrq⟩ := exists_retraction (K := K) (A := A) hb
  obtain ⟨κ, _, col, hcol, hdisj, hrange⟩ := exists_boundaryCollars hman htor
  obtain ⟨i, hi⟩ := exists_interiorPush hman
  have : T2Space P := hman.t2Space
  have hopenX : IsOpen (univ \ boundary 3 P : Set P) := by
    rw [← compl_eq_univ_sdiff]
    exact (isClosed_boundary_of_forall_exists_chart
      fun x => hman.exists_halfSpace_chart x).isOpen_compl
  let f : (univ \ boundary 3 P : Set P) → P := Subtype.val
  have hf : IsOpenEmbedding f := hopenX.isOpenEmbedding_subtypeVal
  have : CompactSpace (truncatedAt K A (1 / 2)) :=
    isCompact_iff_compactSpace.1 (heq ▸ h.isCompact_truncatedModel)
  -- the collars of the model
  choose lc hlc hlcr hlcv using fun a : A => exists_linkCollar hA hb a.2
  let θl : ∀ a : A, Canon.Torus ≃ₜ cuspLink K a.1 (1 / 2) := fun a =>
    (hlink a.1 (hmemA.1 a.2)).some
  let col' : A → Canon.Torus × Ico (0 : ℝ) 1 → truncatedAt K A (1 / 2) := fun a p =>
    lc a (θl a p.1, p.2)
  have hcol' : ∀ a, IsOpenEmbedding (col' a) := fun a =>
    (hlc a).comp ((θl a).isOpenEmbedding.prodMap IsOpenEmbedding.id)
  have hdisj' : Pairwise fun a a' => Disjoint (range (col' a)) (range (col' a')) := by
    intro a a' haa'
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
    have h1 : 0 < (col' a p).1 a.1 := (hlcr a).le (mem_range_self _)
    have h2 : 0 < (col' a p).1 a'.1 := hp' ▸ (hlcr a').le (mem_range_self _)
    have hwt := cuspWeight_eq hA (col' a p).2.1 a.2 h1
    obtain ⟨s, hs, -, hzero⟩ := mem_iUnion₂.1 (col' a p).2.1
    exact haa' (Subtype.ext (hA s hs a.1 (by_contra fun hn => h1.ne' (hzero _ hn)) a'.1
      (by_contra fun hn => h2.ne' (hzero _ hn)) a.2 a'.2))
  let f' : (univ \ boundary 3 P : Set P) → truncatedAt K A (1 / 2) := fun x => sq (Φ₀ x)
  have hf' : IsOpenEmbedding f' := hsq.comp Φ₀.isOpenEmbedding
  have hf'r : range f' = {y | cuspWeight A y.1 < 1 / 2} :=
    (Φ₀.surjective.range_comp sq).trans hsqr
  have hzero : (⋃ a, range fun z => col' a (z, ⟨0, left_mem_Ico.2 one_pos⟩)) =
      {y | cuspWeight A y.1 = 1 / 2} := by
    ext y
    simp only [mem_iUnion, mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨a, z, rfl⟩
      have hv := (hlcv a (θl a z, ⟨0, left_mem_Ico.2 one_pos⟩)).2
      simp only [sub_zero, one_mul] at hv
      rw [cuspWeight_eq hA (col' a _).2.1 a.2 (lt_of_lt_of_eq hb.1 hv.symm)]
      exact hv
    · intro hy
      obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hy.trans_ne hb.1.ne')
      have hnn : 0 ≤ y.1 a := by
        obtain ⟨s, -, ⟨hnn, -⟩, -⟩ := mem_iUnion₂.1 y.2.1
        exact hnn a
      obtain ⟨⟨z, s⟩, hzs⟩ := (hlcr ⟨a, ha⟩).ge (show 0 < y.1 a from hnn.lt_of_ne' hne)
      refine ⟨⟨a, ha⟩, (θl ⟨a, ha⟩).symm z, ?_⟩
      show lc _ (θl _ ((θl _).symm z), _) = y
      rw [(θl _).apply_symm_apply, ← hzs]
      congr 2
      refine Subtype.ext ?_
      have hv := (hlcv ⟨a, ha⟩ (z, s)).2
      rw [hzs, ← cuspWeight_eq hA y.2.1 ha (hnn.lt_of_ne' hne), hy] at hv
      show (0 : ℝ) = s
      linarith
  have hrange' : range f' = (⋃ a, range fun z => col' a (z, ⟨0, left_mem_Ico.2 one_pos⟩))ᶜ := by
    rw [hzero, hf'r]
    ext y
    exact ⟨fun hy => hy.ne, fun hy => lt_of_le_of_ne y.2.2 hy⟩
  have hKc : IsCompact (range i) := isCompact_range i.continuous
  obtain ⟨Φ, hΦK, hΦb⟩ := exists_homeomorph_compactifications hc hf hcol hdisj
    (Subtype.range_coe.trans hrange) hf' hcol' hdisj' hrange' hKc
  refine ⟨Φ.trans (Homeomorph.setCongr heq.symm), ?_, fun c ⟨lift, hlift, hliftc⟩ => ?_⟩
  · ext y
    obtain ⟨y', rfl⟩ : ∃ y', Homeomorph.setCongr heq.symm y' = y :=
      (Homeomorph.setCongr heq.symm).surjective y
    have himg : Φ '' (boundary 3 P) = {z | cuspWeight A z.1 = 1 / 2} := by
      have h1 : (range f)ᶜ = boundary 3 P := by
        ext x
        simp [f]
      rw [h1] at hΦb
      rw [hΦb, hrange', hzero, compl_compl]
    rw [← boundary_eq_preimage_frontier hman]
    show _ ∈ (Homeomorph.setCongr heq.symm ∘ Φ) '' _ ↔ _
    rw [image_comp, himg, (Homeomorph.setCongr heq.symm).injective.mem_set_image]
    show cuspWeight A y'.1 = 1 / 2 ↔ ∃ v, IsCuspVertex v ∧ y'.1 v = 1 / 2
    constructor
    · intro hy
      obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hy.trans_ne hb.1.ne')
      obtain ⟨s, -, ⟨hnn, -⟩, -⟩ := mem_iUnion₂.1 y'.2.1
      exact ⟨a, hmemA.1 ha, by rw [← cuspWeight_eq hA y'.2.1 ha ((hnn a).lt_of_ne' hne), hy]⟩
    · rintro ⟨v, hv, hvy⟩
      rw [cuspWeight_eq hA y'.2.1 (hmemA.2 hv) (by rw [hvy]; exact hb.1), hvy]
  · -- the interior
    let ι₀ : C((univ \ boundary 3 P : Set P), P) := ⟨Subtype.val, continuous_subtype_val⟩
    let κ₀ : C(truncatedAt K A (1 / 2), truncatedModel (labels B '' C)) :=
      ⟨Homeomorph.setCongr heq.symm, (Homeomorph.setCongr heq.symm).continuous⟩
    let cX : C((univ \ boundary 3 P : Set P), offCusps K A) :=
      ⟨fun x => ⟨(c x.1).1, (c x.1).2.1, lt_of_le_of_lt
        (((cuspWeight_le_iff hA hb.1.le (c x.1).2.1).2 fun v hv => (c x.1).2.2 v (hmemA.1 hv)))
        hb.2⟩, (continuous_subtype_val.comp
          (c.continuous.comp continuous_subtype_val)).subtype_mk _⟩
    have hproj : IsOpenQuotientMap S.proj :=
      ⟨fun x => ⟨(S.homeomorph x).out, by simp [CompleteStructure.proj]⟩, S.proj_continuous,
        S.isOpenMap_proj_covering⟩
    let Φc : C((univ \ boundary 3 P : Set P), offCusps K A) := ⟨Φ₀, Φ₀.continuous⟩
    let θc : C(UpperHalfSpace, coneSlice τ future) := ⟨θ, θ.continuous⟩
    have hZ : ∀ v ∈ future, τ v = 1 → developedPoint B τ C q v ∈ offCusps K A :=
      fun v hv h1 => by
        have := (Φ₀ (S.proj (θ.symm ⟨v, hv, h1⟩))).2
        rw [hΦ₀, θ.apply_symm_apply] at this
        exact this
    have hhom : cX.Homotopic Φc :=
      h.homotopic_of_lifts (Z := offCusps K A) (f₀ := cX) (f₁ := Φc) hproj hZ lift θc hliftc
        (fun a => (hΦ₀ a).symm) fun a b hab => by
          obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hab
          exact ⟨⟨γ, hγ⟩, hlift ⟨γ, hγ⟩ a, hθ ⟨γ, hγ⟩ a⟩
    have h1 : (c.comp ι₀).Homotopic (κ₀.comp (sq.comp Φc)) := by
      have hcr : c.comp ι₀ = κ₀.comp (r.comp cX) := by
        ext1 x
        refine Subtype.ext ?_
        exact (hr (cX x) (by
          rw [← heq]
          exact (c x.1).2)).symm
      rw [hcr]
      refine (ContinuousMap.Homotopic.refl κ₀).comp ?_
      exact ((ContinuousMap.Homotopic.refl r).comp hhom).trans
        ((hrq sq hsqv).symm.comp (ContinuousMap.Homotopic.refl _))
    have hΨi : (⟨_, (Φ.trans (Homeomorph.setCongr heq.symm)).continuous⟩ : C(P, _)).comp
        (ι₀.comp i) = (κ₀.comp (sq.comp Φc)).comp i := by
      ext1 x
      exact congrArg (Homeomorph.setCongr heq.symm) (hΦK (i x) (mem_range_self x))
    have e1 : (c.comp (ι₀.comp i)).Homotopic c := by
      simpa using (ContinuousMap.Homotopic.refl c).comp hi
    have e2 : ((⟨_, (Φ.trans (Homeomorph.setCongr heq.symm)).continuous⟩ : C(P, _)).comp
        (ι₀.comp i)).Homotopic ((Φ.trans (Homeomorph.setCongr heq.symm) :
          P ≃ₜ truncatedModel (labels B '' C)) :
          C(P, truncatedModel (labels B '' C))) := by
      simpa using (ContinuousMap.Homotopic.refl
        ((Φ.trans (Homeomorph.setCongr heq.symm) : P ≃ₜ truncatedModel (labels B '' C)) :
          C(P, truncatedModel (labels B '' C)))).comp hi
    rw [hΨi] at e2
    exact (e1.symm.trans (h1.comp (ContinuousMap.Homotopic.refl i))).trans e2

end LowDimensionalTopology.Tower
