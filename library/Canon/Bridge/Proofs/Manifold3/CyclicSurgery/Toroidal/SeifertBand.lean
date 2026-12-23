/-
A vertical band between two boundary tori of a Seifert fibred piece.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertBaseStrip
import Canon.Lemmas.TopManifold.BoundaryCharts
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Manifold3.BoundarySlope
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.AnnulusTree

/-!
# A vertical band between two boundary tori

The space of fibres of a toral piece is a compact surface whose boundary consists of the circles
under the boundary tori.  Between the circles of two tori there is a strip without exceptional
point, and over it the fibration is a product: a band of annuli from the one torus to the other,
off all other tori.

## Main results

* `Manifold3.CyclicSurgery.exists_baseCircle`: the circle under a boundary torus.
* `Manifold3.CyclicSurgery.exists_verticalBand`: the band.
-/

open Set Topology Function Bundle
open NormalSurfaces.SeifertBase (HalfPlane baseInterior exceptional exists_plane_chart
  exists_halfPlane_chart exists_trivializations finite_exceptional
  exceptional_subset_baseInterior isOpen_baseInterior)
open NormalSurfaces.TorusUniqueness (IsToralPiece exists_torus_fibres isPreconnected_baseInterior)
open scoped Manifold unitInterval

noncomputable section

namespace Manifold3.CyclicSurgery

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 3) P] {k : ℕ}

/-- The boundary of a piece is that of its tori. -/
theorem manifoldBoundary_eq_iUnion (hP : IsToralPiece P) (T : BoundaryTori P k) :
    Canon.manifoldBoundary 3 P = ⋃ i, range (T.torus i) := by
  rw [← TopManifold.boundary_eq_other_of_other hP.isIrreducible.1,
    TopManifold.boundary_eq_modelBoundary, T.iUnion_range]

/-- A boundary torus is a component of the boundary. -/
theorem connectedComponentIn_eq_range (hP : IsToralPiece P) (T : BoundaryTori P k) (i : Fin k)
    (a : Circle × Circle) :
    connectedComponentIn (Canon.manifoldBoundary 3 P) (T.torus i a) = range (T.torus i) := by
  have hbd := manifoldBoundary_eq_iUnion hP T
  have hmem : T.torus i a ∈ Canon.manifoldBoundary 3 P :=
    hbd.symm.subset (mem_iUnion.2 ⟨i, mem_range_self a⟩)
  refine Subset.antisymm ?_ ((isPreconnected_range (T.isEmbedding i).continuous)
    |>.subset_connectedComponentIn (mem_range_self a)
      ((subset_iUnion _ i).trans hbd.symm.subset))
  have hcl : ∀ l, IsClosed (range (T.torus l)) := fun l =>
    have := hP.isOrientableManifold.1.t2Space
    (isCompact_range (T.isEmbedding l).continuous).isClosed
  intro z hz
  obtain ⟨l, hl⟩ := mem_iUnion.1 (hbd.subset (connectedComponentIn_subset _ _ hz))
  by_contra hzi
  have hli : l ≠ i := fun h => hzi (h ▸ hl)
  obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    (range (T.torus i)) (⋃ m ∈ ({i}ᶜ : Set (Fin k)), range (T.torus m)) (hcl i)
    ((toFinite _).isClosed_biUnion fun m _ => hcl m) (fun y hy => by
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hbd.subset (connectedComponentIn_subset _ _ hy))
      by_cases hmi : m = i
      · exact .inl (hmi ▸ hm)
      · exact .inr (mem_biUnion hmi hm))
    ⟨_, mem_connectedComponentIn hmem, mem_range_self a⟩ ⟨z, hz, mem_biUnion hli hl⟩
  obtain ⟨m, hm, hw'⟩ := mem_iUnion₂.1 hw'
  exact disjoint_left.1 (T.disjoint hm) hw' hw

/-- **The circle under a boundary torus**, in coordinates of the torus in which the fibres are the
circles `{u} × S¹`. -/
theorem exists_baseCircle (hP : IsToralPiece P) (S : SeifertFibration P) (T : BoundaryTori P k)
    (i : Fin k) :
    ∃ (e : Circle × Circle ≃ₜ Circle × Circle) (γ : C(Circle, Quotient S.fibres)), Injective γ ∧
      (∀ a, S.fibreMk (T.torus i (e a)) = γ a.1) ∧
      S.fibreMk ⁻¹' range γ = range (T.torus i) := by
  have hmem : T.torus i (1, 1) ∈ Canon.manifoldBoundary 3 P :=
    (manifoldBoundary_eq_iUnion hP T).symm.subset (mem_iUnion.2 ⟨i, mem_range_self _⟩)
  obtain ⟨h, hh, hsat, -⟩ := exists_torus_fibres hP S hmem
  have hcc := connectedComponentIn_eq_range hP T i (1, 1)
  let e : Circle × Circle ≃ₜ Circle × Circle :=
    h.trans ((Homeomorph.setCongr hcc).trans (T.isEmbedding i).toHomeomorph.symm)
  have he : ∀ a, T.torus i (e a) = (h a : P) := fun a =>
    congrArg Subtype.val ((T.isEmbedding i).toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hcc (h a)))
  let γ : C(Circle, Quotient S.fibres) := ⟨fun u => S.fibreMk (T.torus i (e (u, 1))),
    S.continuous_fibreMk.comp
      ((T.isEmbedding i).continuous.comp (e.continuous.comp (Continuous.prodMk_left 1)))⟩
  have hγ : ∀ a : Circle × Circle, S.fibreMk (T.torus i (e a)) = γ a.1 := fun a =>
    S.fibreMk_eq_iff.2 (by rw [he, he]; exact (hh a (a.1, 1)).2 rfl)
  refine ⟨e, γ, fun u u' huu => ?_, hγ, ?_⟩
  · have h1 := S.fibreMk_eq_iff.1 huu
    rw [he, he] at h1
    exact (hh _ _).1 h1
  · refine Subset.antisymm ?_ ?_
    · rintro y ⟨u, hu⟩
      have h1 := S.fibreMk_eq_iff.1 hu
      rw [he] at h1
      exact hcc.subset (hsat _ y h1)
    · rintro _ ⟨a, rfl⟩
      exact ⟨(e.symm a).1, by rw [← hγ, e.apply_symm_apply]⟩

omit [ChartedSpace (EuclideanHalfSpace 3) P] in
/-- The boundary of the space of fibres of a piece is the image of its boundary, and the space is
a compact surface. -/
theorem isTopologicalManifold_fibreSpace (hP : IsToralPiece P) (S : SeifertFibration P) :
    TopManifold.IsTopologicalManifold 2 (Quotient S.fibres) ∧
      TopManifold.boundary 2 (Quotient S.fibres) = (baseInterior S)ᶜ := by
  have := hP.compactSpace
  have := S.t2Space_fibreSpace
  let toE : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph
  have htoE : ∀ z : ℂ, toE z 0 = z.re ∧ toE z 1 = z.im := fun z => by
    simp [toE, Complex.orthonormalBasisOneI, Complex.basisOneI]
  -- the half plane as the half space: the imaginary part is the coordinate of index zero
  let swap : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => toE ⟨z.im, z.re⟩
      invFun := fun v => ⟨(toE.symm v).im, (toE.symm v).re⟩
      left_inv := fun z => by simp
      right_inv := fun v => by simp
      continuous_toFun := by
        simp only [Complex.mk_eq_add_mul_I]
        fun_prop
      continuous_invFun := by
        simp only [Complex.mk_eq_add_mul_I]
        fun_prop }
  let toH : HalfPlane ≃ₜ EuclideanHalfSpace 2 := swap.subtype fun z => by
    show 0 ≤ z.im ↔ 0 ≤ toE ⟨z.im, z.re⟩ 0
    rw [(htoE _).1]
  have hin : ∀ b ∈ baseInterior S, ∃ Φ : OpenPartialHomeomorph (Quotient S.fibres)
      (EuclideanSpace ℝ (Fin 2)), b ∈ Φ.source := fun b hb => by
    obtain ⟨e, he⟩ := exists_plane_chart S ⟨b, hb⟩
    have : Nonempty (baseInterior S) := ⟨⟨b, hb⟩⟩
    have hv : IsOpenEmbedding (Subtype.val : baseInterior S → Quotient S.fibres) :=
      (isOpen_baseInterior S).isOpenEmbedding_subtypeVal
    exact ⟨(hv.toOpenPartialHomeomorph _).symm.trans (e.trans toE.toOpenPartialHomeomorph),
      ⟨⟨⟨b, hb⟩, mem_univ _, rfl⟩, by
        show (hv.toOpenPartialHomeomorph _).symm ((⟨b, hb⟩ : baseInterior S) : Quotient S.fibres) ∈
          (e.trans toE.toOpenPartialHomeomorph).source
        rw [hv.toOpenPartialHomeomorph_left_inv]
        exact ⟨he, mem_univ _⟩⟩⟩
  have hout : ∀ b ∉ baseInterior S, ∃ Φ : OpenPartialHomeomorph (Quotient S.fibres)
      (EuclideanHalfSpace 2), b ∈ Φ.source ∧ (Φ b).1 0 = 0 := fun b hb => by
    obtain ⟨x, hx, rfl⟩ := notMem_compl_iff.1 hb
    obtain ⟨j, hj, hj0, -, -⟩ := exists_halfPlane_chart S hx
    have : Nonempty HalfPlane := ⟨⟨0, le_rfl⟩⟩
    refine ⟨(hj.toOpenPartialHomeomorph j).symm.trans toH.toOpenPartialHomeomorph,
      ⟨⟨⟨0, le_rfl⟩, mem_univ _, hj0⟩, mem_univ _⟩, ?_⟩
    show (toH ((hj.toOpenPartialHomeomorph j).symm (S.fibreMk x))).1 0 = 0
    rw [← hj0, hj.toOpenPartialHomeomorph_left_inv]
    exact (htoE _).1
  have hsec : SecondCountableTopology (Quotient S.fibres) := S.secondCountableTopology_fibreSpace
  refine ⟨⟨hsec, inferInstance, fun b => ?_⟩, Subset.antisymm (fun b hb hbi => ?_) hout⟩
  · by_cases hb : b ∈ baseInterior S
    · exact .inl (hin b hb)
    · exact .inr ⟨inferInstance, hout b hb⟩
  · obtain ⟨Φ, hΦ⟩ := hin b hbi
    exact TopManifold.notMem_boundary_of_mem_source Φ hΦ hb

/-- **A collar of the circle under a boundary torus**, off the exceptional points. -/
theorem exists_baseCollar (hP : IsToralPiece P) (S : SeifertFibration P) (T : BoundaryTori P k)
    (i : Fin k) {γ : C(Circle, Quotient S.fibres)} (hγ : Injective γ)
    (hγT : S.fibreMk ⁻¹' range γ = range (T.torus i)) :
    ∃ κ : C(Circle × I, Quotient S.fibres), Injective κ ∧ (∀ u, κ (u, 0) = γ u) ∧
      IsOpen (κ '' {p | (p.2 : ℝ) < 1}) ∧ (∀ p, κ p ∈ baseInterior S ↔ 0 < (p.2 : ℝ)) ∧
      Disjoint (range κ) (exceptional S) := by
  have := hP.compactSpace
  have := S.t2Space_fibreSpace
  have : CompactSpace (Quotient S.fibres) :=
    ⟨S.fibreMk_surjective.range_eq ▸ isCompact_range S.continuous_fibreMk⟩
  obtain ⟨hB, hBb⟩ := isTopologicalManifold_fibreSpace hP S
  obtain ⟨c, hc, hc0, hct, hco⟩ := TopManifold.exists_boundaryCollar hB
  have hbd := manifoldBoundary_eq_iUnion hP T
  have hbe : TopManifold.boundary 3 P = Canon.manifoldBoundary 3 P :=
    TopManifold.boundary_eq_other_of_other hP.isIrreducible.1
  have hγB : ∀ u, γ u ∈ TopManifold.boundary 2 (Quotient S.fibres) := fun u => by
    obtain ⟨y, hy⟩ := S.fibreMk_surjective (γ u)
    rw [hBb, ← hy]
    exact fun h => h ⟨y, hbe.symm.subset (hbd.symm.subset
      (mem_iUnion.2 ⟨i, hγT.subset ⟨u, hy.symm⟩⟩)), rfl⟩
  -- the finitely many exceptional points stay above some height
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ y t, c (y, t) ∈ exceptional S → δ < (t : ℝ) := by
    have hfin : (c ⁻¹' exceptional S).Finite :=
      (finite_exceptional S).preimage hc.injective.injOn
    have hpos : ∀ q ∈ c ⁻¹' exceptional S, 0 < (q.2 : ℝ) := fun q hq =>
      q.2.2.1.lt_of_ne fun h => by
        have h0 : q.2 = 0 := Subtype.ext h.symm
        have hB0 : c q ∈ TopManifold.boundary 2 (Quotient S.fibres) := by
          obtain ⟨y, t⟩ := q
          simp only at h0
          rw [h0, hc0]
          exact y.2
        exact hBb.subset hB0 (exceptional_subset_baseInterior S hq)
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ c ⁻¹' exceptional S, δ < (q.2 : ℝ) := by
      rw [hfin.eventually_all]
      exact fun q hq => nhdsWithin_le_nhds (Iio_mem_nhds (hpos q hq))
    obtain ⟨δ, hδq, hδ0, hδ1⟩ := (hev.and (Ioc_mem_nhdsGT zero_lt_one)).exists
    exact ⟨δ, hδ0, hδ1, fun y t h => hδq (y, t) h⟩
  let sc : I → I := fun t => ⟨δ * t, mul_nonneg hδ0.le t.2.1,
    mul_le_one₀ hδ1 t.2.1 t.2.2⟩
  let g : Circle → TopManifold.boundary 2 (Quotient S.fibres) := fun u => ⟨γ u, hγB u⟩
  have hg : Continuous g := γ.continuous.subtype_mk _
  let κ : C(Circle × I, Quotient S.fibres) := ⟨fun p => c (g p.1, sc p.2),
    c.continuous.comp ((hg.comp continuous_fst).prodMk
      (((continuous_const.mul (continuous_subtype_val.comp continuous_snd))).subtype_mk _))⟩
  refine ⟨κ, fun p q h => ?_, fun u => ?_, ?_, fun p => ⟨fun hp => ?_, fun hp => ?_⟩,
    disjoint_left.2 ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (hc.injective h)
    have h3 : δ * (p.2 : ℝ) = δ * q.2 := congrArg Subtype.val h2
    exact Prod.ext (hγ (congrArg Subtype.val h1)) (Subtype.ext (mul_left_cancel₀ hδ0.ne' h3))
  · show c (g u, sc 0) = γ u
    rw [show sc 0 = 0 from Subtype.ext (mul_zero δ), hc0]
  · -- the circle is open in the boundary
    have hopen : IsOpen (range g) := by
      have hrest : IsClosed (range g)ᶜ := by
        have heq : (range g)ᶜ = Subtype.val ⁻¹' (S.fibreMk '' ⋃ l ∈ ({i}ᶜ : Set (Fin k)),
            range (T.torus l)) := by
          ext ⟨b, hb⟩
          constructor
          · intro hnot
            rw [hBb] at hb
            obtain ⟨y, hy, rfl⟩ := notMem_compl_iff.1 hb
            obtain ⟨l, hl⟩ := mem_iUnion.1 (hbd.subset (hbe.subset hy))
            refine ⟨y, mem_biUnion (x := l) (fun hli => hnot ?_) hl, rfl⟩
            obtain ⟨u, hu⟩ := hγT.symm.subset ((show l = i from hli) ▸ hl)
            exact ⟨u, Subtype.ext hu⟩
          · rintro ⟨y, hy, hyb⟩ ⟨u, hu⟩
            obtain ⟨l, hl, hy⟩ := mem_iUnion₂.1 hy
            refine disjoint_left.1 (T.disjoint hl) hy (hγT.subset ⟨u, ?_⟩)
            exact (congrArg Subtype.val hu).trans hyb.symm
        rw [heq]
        refine IsClosed.preimage continuous_subtype_val (IsCompact.isClosed ?_)
        exact ((toFinite _).isCompact_biUnion fun l _ =>
          isCompact_range (T.isEmbedding l).continuous).image S.continuous_fibreMk
      simpa using hrest.isOpen_compl
    obtain ⟨G, hG, hGV⟩ := hc.isInducing.isOpen_iff.1
      ((hopen.preimage continuous_fst).inter (isOpen_lt
        (continuous_subtype_val.comp continuous_snd) continuous_const) :
      IsOpen (Prod.fst ⁻¹' range g ∩
        {p : TopManifold.boundary 2 (Quotient S.fibres) × I | (p.2 : ℝ) < δ}))
    have : κ '' {p | (p.2 : ℝ) < 1} = G ∩ c '' {p | (p.2 : ℝ) < 1} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        have h1 : δ * (p.2 : ℝ) < δ := mul_lt_of_lt_one_right hδ0 hp
        exact ⟨hGV.symm.subset ⟨mem_range_self _, h1⟩,
          _, show δ * (p.2 : ℝ) < 1 from h1.trans_le hδ1, rfl⟩
      · rintro y ⟨hy, q, -, rfl⟩
        obtain ⟨⟨u, hu⟩, hq⟩ := hGV.subset hy
        refine ⟨(u, ⟨(q.2 : ℝ) / δ, div_nonneg q.2.2.1 hδ0.le,
          (div_le_one hδ0).2 (le_of_lt hq)⟩), (div_lt_one hδ0).2 hq, ?_⟩
        exact congrArg c (Prod.ext hu (Subtype.ext (mul_div_cancel₀ _ hδ0.ne')))
    rw [this]
    exact hG.inter hco
  · refine p.2.2.1.lt_of_ne fun h => ?_
    have h0 : sc p.2 = 0 := Subtype.ext (by
      show δ * (p.2 : ℝ) = 0
      rw [← h, mul_zero])
    have h1 : κ p ∈ TopManifold.boundary 2 (Quotient S.fibres) := by
      show c (g p.1, sc p.2) ∈ _
      rw [h0, hc0]
      exact (g p.1).2
    exact hBb.subset h1 hp
  · by_contra h
    have h1 : κ p ∈ TopManifold.boundary 2 (Quotient S.fibres) := hBb.symm.subset h
    exact (mul_pos hδ0 hp).ne' (congrArg Subtype.val (hct _ _ h1))
  · rintro _ ⟨p, rfl⟩ hp
    exact absurd (hδ _ _ hp) (not_lt.2 (mul_le_of_le_one_right hδ0.le p.2.2.2))

/-- **A vertical band between two boundary tori**: a product of annuli made of fibres, each
meeting each of the two tori in one fibre and no other torus. -/
theorem exists_verticalBand (hP : IsToralPiece P) (S : SeifertFibration P) (T : BoundaryTori P k)
    {i l : Fin k} (hil : i ≠ l) :
    ∃ e : (Icc (-1 : ℝ) 1 × ℝ) × Circle → P, IsOpenEmbedding e ∧
      (∀ q q', S.fibres.r (e q) (e q') ↔ q.1 = q'.1) ∧
      (∀ q x, S.fibres.r x (e q) → x ∈ range e) ∧
      (∀ q, (q.1.1 : ℝ) = -1 → e q ∈ range (T.torus i)) ∧
      (∀ q, (q.1.1 : ℝ) = 1 → e q ∈ range (T.torus l)) ∧
      ∀ q, -1 < (q.1.1 : ℝ) → (q.1.1 : ℝ) < 1 → ∀ m, e q ∉ range (T.torus m) := by
  have := hP.compactSpace
  have := hP.connectedSpace
  have := S.t2Space_fibreSpace
  have := S.isOrientableManifold.t2Space
  have : CompactSpace (Quotient S.fibres) :=
    ⟨S.fibreMk_surjective.range_eq ▸ isCompact_range S.continuous_fibreMk⟩
  have hbe : TopManifold.boundary 3 P = Canon.manifoldBoundary 3 P :=
    TopManifold.boundary_eq_other_of_other hP.isIrreducible.1
  have hbd := manifoldBoundary_eq_iUnion hP T
  obtain ⟨ei, γi, -, hγi, hγiT⟩ := exists_baseCircle hP S T i
  obtain ⟨el, γl, hγlinj, -, hγlT⟩ := exists_baseCircle hP S T l
  have hxi : T.torus i (1, 1) ∈ TopManifold.boundary 3 P :=
    hbe.symm.subset (hbd.symm.subset (mem_iUnion.2 ⟨i, mem_range_self _⟩))
  obtain ⟨j, hj, hj0, hjE, hjim⟩ := exists_halfPlane_chart S hxi
  -- the edge of the chart lies over the first torus
  have hedge : ∀ z : HalfPlane, (z : ℂ).im = 0 → ∀ y, S.fibreMk y = j z →
      y ∈ range (T.torus i) := by
    intro z hz y hy
    have hbdy : ∀ w : HalfPlane, (w : ℂ).im = 0 → j w ∈ S.fibreMk '' TopManifold.boundary 3 P :=
      fun w hw => notMem_compl_iff.1 fun h => ((hjim w).1 h).ne' hw
    let line : ℝ → Quotient S.fibres := fun x => j ⟨(x : ℂ), by simp⟩
    have hline : Continuous line :=
      hj.continuous.comp (Complex.continuous_ofReal.subtype_mk _)
    have hsub : range line ⊆ range γi ∪
        S.fibreMk '' ⋃ m ∈ ({i}ᶜ : Set (Fin k)), range (T.torus m) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨w, hw, hwx⟩ := hbdy ⟨(x : ℂ), by simp⟩ (by simp)
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hbd.subset (hbe.subset hw))
      by_cases hmi : m = i
      · refine .inl ?_
        show j _ ∈ range γi
        rw [← hwx]
        exact hγiT.symm.subset (hmi ▸ hm)
      · exact .inr ⟨w, mem_biUnion hmi hm, hwx⟩
    have hdisj : Disjoint (range γi) (S.fibreMk '' ⋃ m ∈ ({i}ᶜ : Set (Fin k)),
        range (T.torus m)) := by
      refine disjoint_left.2 fun b hb ⟨w, hw, hwb⟩ => ?_
      obtain ⟨m, hm, hw⟩ := mem_iUnion₂.1 hw
      exact disjoint_left.1 (T.disjoint hm) hw (hγiT.subset (by rw [mem_preimage, hwb]; exact hb))
    have hline0 : line 0 ∈ range γi := by
      show j ⟨((0 : ℝ) : ℂ), _⟩ ∈ _
      simp only [Complex.ofReal_zero]
      rw [hj0, show T.torus i (1, 1) = T.torus i (ei (ei.symm (1, 1))) by rw [ei.apply_symm_apply],
        hγi]
      exact mem_range_self _
    refine hγiT.subset (show S.fibreMk y ∈ range γi from ?_)
    rw [hy, show z = ⟨((z : ℂ).re : ℂ), by simp⟩ from Subtype.ext (Complex.ext rfl hz)]
    by_contra hnot
    obtain ⟨b, -, hb1, hb2⟩ := isPreconnected_closed_iff.1 (isPreconnected_range hline) (range γi) _
      (isCompact_range γi.continuous).isClosed
      (((toFinite _).isCompact_biUnion fun m _ => isCompact_range (T.isEmbedding m).continuous).image
        S.continuous_fibreMk).isClosed
      hsub ⟨_, mem_range_self 0, hline0⟩
      ⟨_, mem_range_self (z : ℂ).re, (hsub (mem_range_self _)).resolve_left hnot⟩
    exact disjoint_left.1 hdisj hb1 hb2
  obtain ⟨κ, hκ, hκ0, hκo, hκO, hκE⟩ := exists_baseCollar hP S T l hγlinj hγlT
  have hjκ : ∀ z : HalfPlane, (z : ℂ).im = 0 → j z ∉ range κ := by
    rintro z hz ⟨p, hp⟩
    obtain ⟨y, hy⟩ := S.fibreMk_surjective (j z)
    have hp0 : p.2 = 0 := Subtype.ext (le_antisymm (le_of_not_gt fun h => ((hjim z).1
      (hp ▸ (hκO p).2 h)).ne' hz) p.2.2.1)
    refine disjoint_left.1 (T.disjoint hil) (hedge z hz y hy) (hγlT.subset ⟨p.1, ?_⟩)
    rw [hy, ← hp, ← hκ0, ← hp0]
  obtain ⟨β, hβ, hβE, hβ0, hβ1, hβm⟩ := exists_baseStrip (isOpen_baseInterior S)
    (isPreconnected_baseInterior hP S) (exists_plane_chart S) (finite_exceptional S) hj hjim hjE κ
    hκ hκo hκO hjκ hκE
  -- the fibration over the strip is trivial
  let f : ℝ × ℝ → Quotient S.fibres := fun p => β (projIcc (-1) 1 (by norm_num) p.1, p.2)
  have hf : Continuous f :=
    hβ.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨Φ, Ψ, hΨ⟩ : ∃ (Φ : P × (ℝ × ℝ) → Circle) (Ψ : (ℝ × ℝ) × Circle → P),
      IsTrivialPullback S.fibreMk f univ Φ Ψ := by
    refine exists_isTrivialPullback_univ fun b => ?_
    obtain ⟨t, ht⟩ := exists_trivializations S ⟨f b, hβE _⟩
    refine ⟨f ⁻¹' t.baseSet, (t.open_baseSet.preimage hf).mem_nhds ht,
      fun x => (t x.1).2, fun q => t.invFun (f q.1, q.2), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · exact continuous_snd.comp_continuousOn (t.continuousOn_toFun.comp continuous_fst.continuousOn
        (fun x hx => t.mem_source.2 (hx.2.symm ▸ hx.1) :
          MapsTo Prod.fst {x : P × (ℝ × ℝ) | x.2 ∈ f ⁻¹' t.baseSet ∧
            S.fibreMk x.1 = f x.2} t.source))
    · exact t.continuousOn_invFun.comp
        ((hf.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => t.mem_target.2 hq.1
    · exact fun b hb v => t.proj_symm_apply' hb
    · exact fun b hb v => by
        show (t (t.invFun (f b, v))).2 = v
        rw [show t (t.invFun (f b, v)) = (f b, v) from t.apply_symm_apply' hb]
    · intro x b hb hx
      show t.invFun (f b, (t x).2) = x
      rw [← hx]
      exact t.symm_apply_mk_proj (t.mem_source.2 (hx ▸ hb))
  let e : (Icc (-1 : ℝ) 1 × ℝ) × Circle → P := fun q => Ψ (((q.1.1 : ℝ), q.1.2), q.2)
  have hfv : ∀ q : Icc (-1 : ℝ) 1 × ℝ, f ((q.1 : ℝ), q.2) = β q := fun q => by
    simp only [f, projIcc_val]
  have hΨc : Continuous Ψ := by simpa [continuousOn_univ] using hΨ.continuousOn_param
  have he : Continuous e := hΨc.comp (by fun_prop)
  have hp : ∀ q, S.fibreMk (e q) = β q.1 := fun q =>
    (hΨ.proj_param _ (mem_univ _) _).trans (hfv q.1)
  obtain ⟨h1, h2⟩ := isOpenEmbedding_of_comp_eq S.continuous_fibreMk hβ he hp
    (fun q v v' hv => by
      rw [← hΨ.coord_param _ (mem_univ _) v, ← hΨ.coord_param _ (mem_univ _) v']
      exact congrArg (fun x => Φ (x, _)) hv)
    fun q x hx => ⟨Φ (x, ((q.1 : ℝ), q.2)),
      hΨ.param_coord x _ (mem_univ _) (hx.trans (hfv q).symm)⟩
  refine ⟨e, h1, fun q q' => by rw [← S.fibreMk_eq_iff, hp, hp, hβ.injective.eq_iff],
    fun q x hx => h2.symm.subset ⟨q.1, ((S.fibreMk_eq_iff.2 hx).trans (hp q)).symm⟩,
    fun q hq => ?_, fun q hq => ?_, fun q h0 h1 m hm => ?_⟩
  · obtain ⟨z, hz, hzb⟩ := hβ0 q.1 hq
    exact hedge z hz _ ((hp q).trans hzb.symm)
  · obtain ⟨p, hp0, hpb⟩ := hβ1 q.1 hq
    refine hγlT.subset ⟨p.1, ?_⟩
    rw [hp, ← hpb, ← hκ0]
    exact congrArg κ (Prod.ext rfl (Subtype.ext hp0.symm))
  · exact hβm q.1 h0 h1 ⟨e q, hbe.symm.subset (hbd.symm.subset (mem_iUnion.2 ⟨m, hm⟩)), hp q⟩

end Manifold3.CyclicSurgery
