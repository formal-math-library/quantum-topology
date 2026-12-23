/-
The point of a compactified surface into which a cusp of the universal cover runs.
-/
import Canon.Lemmas.FareySet.FlipSurface
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.FareySet.LiftUnique
import Canon.Lemmas.Surface.IdealRealization.VertexLimit

/-!
# The marked points under the cusps

Let `K` be a compact Hausdorff space, `P` a finite set of points of `K`, and let an ideal
triangulation on a Farey set live in the universal cover `p : E → S` of `S = K \ P`.  Near every
cusp `p` leaves every compact set of `S`, and the cusp is one end, so `p` converges there to one
point of `P`, the point under the cusp.  When `K` is a surface, every point of `P` is under a
cusp and the cusps under one point form one orbit of the deck transformations: they are the
lifts of one ideal vertex.

## Main definitions and results

* `FareySet.IdealTriangulation.cuspPoint`: the point under a cusp, in `P`
  (`cuspPoint_mem`), with `tendsto_cuspPoint`, `cuspPoint_smul`.
* `FareySet.IdealTriangulation.exists_cuspPoint_eq`: every point of `P` is under a cusp.
* `FareySet.IdealTriangulation.exists_smul_eq_of_cuspPoint_eq`: two cusps under one point are
  translates of each other.
-/

open Filter Topology Set

noncomputable section

namespace FareySet

namespace IdealTriangulation

variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K] {P : Set K}
  {E : Type*} [TopologicalSpace E] {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : K // x ∉ P}} {cusp : C → Filter E}

/-- Near a cusp the projection converges to one of the added points. -/
theorem exists_tendsto_point (T : IdealTriangulation G p cusp ι) (hP : P.Finite) (c : C) :
    ∃ m ∈ P, Tendsto (fun e => (p e).1) (cusp c) (𝓝 m) := by
  have := T.cusp_neBot c
  have hco : ∀ W : Set K, IsOpen W → P ⊆ W → ∀ᶠ e in cusp c, (p e).1 ∈ W := by
    intro W hW hPW
    have hcpt : IsCompact ((Subtype.val : {x : K // x ∉ P} → K) ⁻¹' Wᶜ) := by
      refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).mpr hW.isClosed_compl.isCompact
      exact fun x hx => ⟨⟨x, fun hxP => hx (hPW hxP)⟩, rfl⟩
    filter_upwards [(T.tendsto_cusp c).eventually hcpt.compl_mem_cocompact] with e he
    exact not_not.1 he
  obtain ⟨U, hU, hdisj⟩ := hP.t2_separation
  obtain ⟨B, hB, hBU, hBc⟩ := T.exists_isPreconnected_cusp c _
    (hco (⋃ m ∈ P, U m) (isOpen_biUnion fun m _ => (hU m).2)
      fun m hm => mem_biUnion hm (hU m).1)
  obtain ⟨e₀, he₀⟩ := Filter.nonempty_of_mem hB
  obtain ⟨m, hm, hem⟩ := mem_iUnion₂.1 (hBU he₀)
  refine ⟨m, hm, ?_⟩
  have hBm : ∀ e ∈ B, (p e).1 ∈ U m := by
    have hI : IsPreconnected ((fun e => (p e).1) '' B) := hBc.image _
      (continuous_subtype_val.comp T.isQuotientCoveringMap.isCoveringMap.continuous).continuousOn
    have hne : ((fun e => (p e).1) '' B ∩ U m).Nonempty := ⟨_, ⟨e₀, he₀, rfl⟩, hem⟩
    have h := hI.subset_left_of_subset_union (hU m).2
      (v := ⋃ m' ∈ P \ {m}, U m') (isOpen_biUnion fun m' _ => (hU m').2)
      (disjoint_left.2 fun y hy hy' => by
        obtain ⟨m', hm', hy'⟩ := mem_iUnion₂.1 hy'
        exact disjoint_left.1 (hdisj hm hm'.1 (Ne.symm hm'.2)) hy hy')
      (fun y hy => by
        obtain ⟨e, he, rfl⟩ := hy
        obtain ⟨m', hm', he'⟩ := mem_iUnion₂.1 (hBU he)
        by_cases h : m' = m
        · exact Or.inl (h ▸ he')
        · exact Or.inr (mem_biUnion ⟨hm', h⟩ he'))
      hne
    exact fun e he => h (mem_image_of_mem _ he)
  refine tendsto_nhds.2 fun W hW hmW => ?_
  have hev := hco ((W ∩ U m) ∪ ⋃ m' ∈ P \ {m}, U m')
    ((hW.inter (hU m).2).union (isOpen_biUnion fun m' _ => (hU m').2)) fun m' hm' => by
      by_cases h : m' = m
      · exact Or.inl ⟨h ▸ hmW, h ▸ (hU m).1⟩
      · exact Or.inr (mem_biUnion ⟨hm', h⟩ (hU m').1)
  filter_upwards [hev, hB] with e he heB
  rcases he with he | he
  · exact he.1
  · obtain ⟨m', hm', he'⟩ := mem_iUnion₂.1 he
    exact absurd he' (disjoint_left.1 (hdisj hm hm'.1 (Ne.symm hm'.2)) (hBm e heB))

/-- The point of `P` under a cusp: the limit of the projection near the cusp. -/
def cuspPoint (T : IdealTriangulation G p cusp ι) (hP : P.Finite) (c : C) : K :=
  (T.exists_tendsto_point hP c).choose

/-- The point under a cusp is one of the added points. -/
theorem cuspPoint_mem (T : IdealTriangulation G p cusp ι) (hP : P.Finite) (c : C) :
    T.cuspPoint hP c ∈ P :=
  (T.exists_tendsto_point hP c).choose_spec.1

/-- The projection converges near a cusp to the point under it. -/
theorem tendsto_cuspPoint (T : IdealTriangulation G p cusp ι) (hP : P.Finite) (c : C) :
    Tendsto (fun e => (p e).1) (cusp c) (𝓝 (T.cuspPoint hP c)) :=
  (T.exists_tendsto_point hP c).choose_spec.2

/-- A limit of a projected path is the point under the cusp into which the path runs. -/
theorem cuspPoint_eq_of_tendsto (T : IdealTriangulation G p cusp ι) (hP : P.Finite) {α : Type*}
    {l : Filter α} [l.NeBot] {u : α → E} {c : C} {m : K} (hu : Tendsto u l (cusp c))
    (hm : Tendsto (fun a => (p (u a)).1) l (𝓝 m)) : T.cuspPoint hP c = m :=
  tendsto_nhds_unique ((T.tendsto_cuspPoint hP c).comp hu) hm

/-- Translates of a cusp are over the same point. -/
theorem cuspPoint_smul (T : IdealTriangulation G p cusp ι) (hP : P.Finite) (g : G) (c : C) :
    T.cuspPoint hP (g • c) = T.cuspPoint hP c := by
  have := T.cusp_neBot c
  refine T.cuspPoint_eq_of_tendsto hP (l := cusp c) (u := fun e => g • e) ?_ ?_
  · rw [← T.map_smul_cusp]
    exact tendsto_map
  · simpa only [T.isQuotientCoveringMap.map_smul] using T.tendsto_cuspPoint hP c

section Surface

variable [ChartedSpace (EuclideanHalfSpace 2) K] {n : ℕ}
  {T₀ : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι} {π : C × C × C → Fin n × Fin 3}

omit [CompactSpace K] [ChartedSpace (EuclideanHalfSpace 2) K] in
/-- The glued space of a triangulation of the complement of `P` is open in `K`. -/
theorem isOpenEmbedding_val_toHomeomorph (hP : P.Finite)
    (T₀ : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι) :
    IsOpenEmbedding (Subtype.val ∘ T₀.toHomeomorph) :=
  hP.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp T₀.toHomeomorph.isOpenEmbedding

omit [T2Space K] [CompactSpace K] [ChartedSpace (EuclideanHalfSpace 2) K] in
/-- The glued space of a triangulation of the complement of `P` misses exactly `P`. -/
theorem range_val_toHomeomorph (T₀ : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι) :
    range (Subtype.val ∘ T₀.toHomeomorph) = Pᶜ := by
  rw [T₀.toHomeomorph.surjective.range_comp]
  exact Subtype.range_coe_subtype

omit [ChartedSpace (EuclideanHalfSpace 2) K] in
/-- The point under the first cusp of a lifted corner is the limit of the corner under it. -/
theorem cuspPoint_eq_cornerLimit (T : IdealTriangulation G p cusp ι) (hP : P.Finite)
    (hL : HasFaceLifts p cusp T.label T₀ π) {v x y : C} (hc : IsCorner T.label v x y) :
    T.cuspPoint hP v = Surface.IdealRealization.cornerLimit hP
      (isOpenEmbedding_val_toHomeomorph hP T₀) (range_val_toHomeomorph T₀) (π (v, x, y)) := by
  obtain ⟨L, -, hpL, hv, -, -⟩ := hL v x y hc
  have := neBot_vertexFilter (π (v, x, y)).2
  refine T.cuspPoint_eq_of_tendsto hP (l := vertexFilter (π (v, x, y)).2) hv ?_
  refine (Surface.IdealRealization.tendsto_cornerLimit hP
    (isOpenEmbedding_val_toHomeomorph hP T₀) (range_val_toHomeomorph T₀)
    (π (v, x, y))).congr fun z => ?_
  rw [hpL]
  rfl

/-- Every added point of the surface is under a cusp. -/
theorem exists_cuspPoint_eq (T : IdealTriangulation G p cusp ι) (hP : P.Finite)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π) {m : K}
    (hm : m ∈ P) : ∃ c, T.cuspPoint hP c = m := by
  obtain ⟨q, hq⟩ := Surface.IdealRealization.exists_cornerLimit_eq hP
    (isOpenEmbedding_val_toHomeomorph hP T₀) (range_val_toHomeomorph T₀)
    (range_val_toHomeomorph T₀ ▸ Surface.dense_compl_of_finite hP) hm
  obtain ⟨v, x, y, hc, hq'⟩ := hπ.surj q
  exact ⟨v, by rw [T.cuspPoint_eq_cornerLimit hP hL hc, hq', hq]⟩

omit [T2Space K] [CompactSpace K] [ChartedSpace (EuclideanHalfSpace 2) K] in
/-- Lifted corners over corners of one ideal vertex have translates of one first cusp. -/
theorem exists_smul_eq_of_quot_eq (T : IdealTriangulation G p cusp ι)
    (hπ : IsCornerMap G T.label T₀.side π) {q q' : Fin n × Fin 3}
    (h : Quot.mk (Surface.CornerGlued T₀.side) q = Quot.mk (Surface.CornerGlued T₀.side) q')
    {v x y v' x' y' : C} (hc : IsCorner T.label v x y) (hc' : IsCorner T.label v' x' y')
    (hq : π (v, x, y) = q) (hq' : π (v', x', y') = q') : ∃ g : G, g • v' = v := by
  have := T.isFareyAction
  induction Quot.eqvGen_exact h generalizing v x y v' x' y' with
  | rel a b hab =>
    -- the side of `a` that starts at it is glued to the side that ends at `b`
    obtain ⟨hne, hside⟩ := hab
    have e₁ : T.label s(v, x) = some (T₀.side a.1 a.2) := by rw [hπ.label_eq v x y hc, hq]
    have hr : IsCorner T.label y' v' x' := IsCorner.rotate (IsCorner.rotate hc')
    have e₂ : π (y', v', x') = (b.1, b.2 + 2) := by
      rw [hπ.rotate x' y' v' (IsCorner.rotate hc'), hπ.rotate v' x' y' hc', hq']
      simp [add_assoc]
    have e₃ : T.label s(y', v') = some (T₀.side b.1 (b.2 + 2)) := by
      rw [hπ.label_eq y' v' x' hr, e₂]
    obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ _ (e₃.trans (congrArg some hside.symm)) e₁
    rw [Sym2.map_mk, Sym2.eq_iff] at hg
    rcases hg with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exfalso
      have hc2 : IsCorner T.label (g • y') (g • v') (g • x') :=
        (isCorner_smul_iff (fun g x y => T.label_smul_mk g x y) g).2 hr
      rw [g1, g2] at hc2
      have hxy : g • x' = y := T.face_unique (sbtw_cyclic_left hc2.1) (sbtw_cyclic_left hc.1)
        hc2.2.2.1 hc2.2.2.2 hc.2.2.1 hc.2.2.2
      apply hne
      rw [← hq, ← e₂]
      exact ((hπ.eq_iff y' v' x' v x y hr hc).2
        ⟨g, Prod.ext g1 (Prod.ext g2 hxy)⟩).symm
    · exact ⟨g, g2⟩
  | refl a =>
    obtain ⟨g, hg⟩ := (hπ.eq_iff _ _ _ _ _ _ hc' hc).1 (hq'.trans hq.symm)
    exact ⟨g, congrArg Prod.fst hg⟩
  | symm a b hab ih =>
    obtain ⟨g, hg⟩ := ih (Quot.eqvGen_sound hab) hc' hc hq' hq
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  | trans a b d hab hbd ih₁ ih₂ =>
    obtain ⟨u, w, z, hu, hb⟩ := hπ.surj b
    obtain ⟨g₁, h₁⟩ := ih₁ (Quot.eqvGen_sound hab) hc hu hq hb
    obtain ⟨g₂, h₂⟩ := ih₂ (Quot.eqvGen_sound hbd) hu hc' hb hq'
    exact ⟨g₁ * g₂, by rw [mul_smul, h₂, h₁]⟩

/-- **The cusps under one added point form one orbit.** -/
theorem exists_smul_eq_of_cuspPoint_eq (T : IdealTriangulation G p cusp ι) (hP : P.Finite)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π) {c d : C}
    (h : T.cuspPoint hP c = T.cuspPoint hP d) : ∃ g : G, g • d = c := by
  have aux : ∀ c, ∃ x y, IsCorner T.label c x y := fun c => by
    obtain ⟨v, x, y, hc, e⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three c
    rcases e with rfl | rfl | rfl
    · exact ⟨x, y, hc⟩
    · exact ⟨y, v, hc.rotate⟩
    · exact ⟨v, x, hc.rotate.rotate⟩
  obtain ⟨x, y, hc⟩ := aux c
  obtain ⟨x', y', hc'⟩ := aux d
  rw [T.cuspPoint_eq_cornerLimit hP hL hc, T.cuspPoint_eq_cornerLimit hP hL hc'] at h
  exact T.exists_smul_eq_of_quot_eq hπ
    (Surface.IdealRealization.quot_eq_of_cornerLimit_eq T₀.side_le_two hP _ _ h) hc hc' rfl rfl

end Surface

end IdealTriangulation

end FareySet
