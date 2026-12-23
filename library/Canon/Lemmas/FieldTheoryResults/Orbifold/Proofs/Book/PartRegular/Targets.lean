/-
Targets for straightening a system next to a part that is regular already.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Collar
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Transitions

/-!
# Straightening next to a part of a system

Some tetrahedra of a system are kept.  Near the centre of a free face of another one the collar,
and near the centre of a face between a kept tetrahedron and another one a chart of space that
extends the kept one, are half spaces inside the other tetrahedra which meet the kept part and the
boundary in the plane.  Several half spaces are straightened at once.

## Main definitions

* `FieldTheoryResults.Orbifold.cellPart`: the points of some of the tetrahedra.

## Main results

* `FieldTheoryResults.Orbifold.exists_straightened_family`: several half spaces straightened at once.
* `FieldTheoryResults.Orbifold.exists_collar_target`, `FieldTheoryResults.Orbifold.exists_join_target`: the
  half spaces at the two kinds of faces.
-/

open Set Filter Function Topology Metric DefectTQFT
open DefectTQFT.TetraSystem
open scoped Manifold ContDiff
open BordismB RibbonGraphB

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **Several half spaces straightened at once.**  Embeddings `e i` of pieces of the half space
that agree on the plane with open embeddings `J i`, meeting `A` exactly in the plane, become equal
to them near the origins by one isotopy relative to `A`. -/
theorem exists_straightened_family {X : Type*} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    {ι : Type*} [Finite ι] {A : Set X} (e J : ι → (ℝ × ℝ × ℝ) → X)
    (N : ι → Set (ℝ × ℝ × ℝ)) (hN : ∀ i, IsOpen (N i)) (hN0 : ∀ i, (0 : ℝ × ℝ × ℝ) ∈ N i)
    (hJ : ∀ i, IsOpenEmbedding fun p : {p : ℝ × ℝ × ℝ // p ∈ N i ∧ 0 ≤ p.2.2} => J i p)
    (hJA : ∀ i, ∀ p ∈ N i, 0 ≤ p.2.2 → (J i p ∈ A ↔ p.2.2 = 0))
    (he : ∀ i, ContinuousOn (e i) (ball 0 (1 / 12) ∩ {p | 0 ≤ p.2.2}))
    (heinj : ∀ i, InjOn (e i) (ball 0 (1 / 12) ∩ {p | 0 ≤ p.2.2}))
    (hagree : ∀ i, ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), p.2.2 = 0 → e i p = J i p)
    (hne : Injective fun i => e i 0) :
    ∃ h : X ≃ₜ X, Canon.IsIsotopicToIdRel A h ∧
      ∀ i, ∀ᶠ p in 𝓝[{p : ℝ × ℝ × ℝ | 0 ≤ p.2.2}] 0, h (e i p) = J i p := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have h00 : ∀ i, e i 0 = J i 0 ∧ J i 0 ∈ A := fun i =>
    ⟨(hagree i).self_of_nhds rfl, (hJA i 0 (hN0 i) le_rfl).2 rfl⟩
  suffices key : ∀ s : Finset ι, ∃ h : X ≃ₜ X, Canon.IsIsotopicToIdRel A h ∧
      ∀ i ∈ s, ∀ᶠ p in 𝓝[{p : ℝ × ℝ × ℝ | 0 ≤ p.2.2}] 0, h (e i p) = J i p by
    obtain ⟨h, hh, hs⟩ := key Finset.univ
    exact ⟨h, hh, fun i => hs i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨_, Canon.isIsotopicToIdRel_refl A, by simp⟩
  | insert a s has ih =>
    obtain ⟨h, hh, hs⟩ := ih
    obtain ⟨K, -, hK⟩ := hh.exists_homotopy
    have hfix : ∀ x ∈ A, h x = x := fun x hx => (K.apply_one x).symm.trans (hK 1 x hx)
    obtain ⟨U₀, hU₀, hU₀o, hU₀0⟩ := _root_.eventually_nhds_iff.1 (hagree a)
    set S : Set X := (fun i => e i 0) '' (s : Set ι)
    have hrange : range (fun p : {p : ℝ × ℝ × ℝ // p ∈ N a ∧ 0 ≤ p.2.2} => J a p) ∈ 𝓝 (J a 0) :=
      (hJ a).isOpen_range.mem_nhds ⟨⟨0, hN0 a, le_rfl⟩, rfl⟩
    have hSa : J a 0 ∉ S := by
      rintro ⟨i, hi, hia⟩
      exact has ((hne (hia.trans (h00 a).1.symm) : i = a) ▸ hi)
    obtain ⟨O, hO, hOc, hOs⟩ := exists_mem_nhds_isClosed_subset
      (inter_mem hrange ((s.finite_toSet.image _).isClosed.isOpen_compl.mem_nhds hSa))
    obtain ⟨f, hf, hev⟩ := exists_isotopic_straightening (e := h ∘ e a) (hN a) (hN0 a) (hJ a)
      ((isOpen_ball.inter hU₀o).inter (hN a))
      ⟨⟨mem_ball_self (by norm_num), hU₀0⟩, hN0 a⟩
      (h.continuous.comp_continuousOn ((he a).mono fun p hp => ⟨hp.1.1.1, hp.2⟩))
      (fun p hp q hq hpq =>
        heinj a ⟨hp.1.1.1, hp.2⟩ ⟨hq.1.1.1, hq.2⟩ (h.injective hpq))
      (fun p hp h0 => (congrArg h (hU₀ p hp.1.2 h0)).trans
        (hfix _ ((hJA a p hp.2 h0.ge).2 h0))) hO
    have hfA : A ⊆ Oᶜ ∪ J a '' (N a ∩ {p | p.2.2 = 0}) := fun y hy => by
      by_cases hyO : y ∈ O
      · obtain ⟨p, rfl⟩ := (hOs hyO).1
        exact Or.inr ⟨p, ⟨p.2.1, (hJA a p p.2.1 p.2.2).1 hy⟩, rfl⟩
      · exact Or.inl hyO
    obtain ⟨K', -, hK'⟩ := hf.exists_homotopy
    refine ⟨h.trans f, hh.trans (hf.mono hfA), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hev
    have hcont : Tendsto (fun p => h (e i p)) (𝓝[{p : ℝ × ℝ × ℝ | 0 ≤ p.2.2}] 0)
        (𝓝 (e i 0)) := by
      have h' := (h.continuous.comp_continuousOn (he i)) 0
        ⟨mem_ball_self (by norm_num), (le_refl 0 : (0 : ℝ) ≤ 0)⟩
      have h'' := continuousWithinAt_inter (ball_mem_nhds 0 (by norm_num)) |>.1
        (inter_comm (ball (0 : ℝ × ℝ × ℝ) (1 / 12)) _ ▸ h')
      have e0 : h (e i 0) = e i 0 := hfix _ ((h00 i).1.symm ▸ (h00 i).2)
      exact e0 ▸ h''
    filter_upwards [hs i hi, hcont.eventually (hOc.isOpen_compl.mem_nhds fun hyO =>
      (hOs hyO).2 ⟨i, hi, rfl⟩)] with p hp hpO
    exact ((K'.apply_one _).symm.trans (hK' 1 _ (Or.inl hpO))).trans hp

section Part

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

/-- The points of some of the tetrahedra. -/
def cellPart (s : Set (Fin T.card)) : Set W :=
  ⋃ t ∈ s, range (T.cell t)

/-- A part is closed. -/
theorem isClosed_cellPart [T2Space W] (s : Set (Fin T.card)) : IsClosed (cellPart T s) :=
  s.toFinite.isClosed_biUnion fun t _ => (isCompact_range (T.cell t).continuous).isClosed

/-- A part and the other tetrahedra cover. -/
theorem cellPart_union_compl (s : Set (Fin T.card)) : cellPart T sᶜ ∪ cellPart T s = univ :=
  eq_univ_of_forall fun x => by
    obtain ⟨t, y, rfl⟩ := T.cell_surjective x
    by_cases ht : t ∈ s
    exacts [Or.inr (mem_iUnion₂.2 ⟨t, ht, y, rfl⟩), Or.inl (mem_iUnion₂.2 ⟨t, ht, y, rfl⟩)]

/-- A tetrahedron of a part stays in it. -/
theorem chart_mem_cellPart {s : Set (Fin T.card)} {t : Fin T.card} (ht : t ∈ s) (p : ℝ × ℝ × ℝ) :
    T.chart t p ∈ cellPart T s := by
  refine mem_iUnion₂.2 ⟨t, ht, ?_⟩
  unfold chart
  split <;> exact mem_range_self _

/-- Two tetrahedra of a part sewn together stay in it. -/
theorem sew_mem_cellPart {s : Set (Fin T.card)} {a b : Fin T.card × Fin 4} (ha : a.1 ∈ s)
    (hb : b.1 ∈ s) (w : ℝ × ℝ × ℝ) : T.sew a b w ∈ cellPart T s := by
  unfold sew
  split
  exacts [chart_mem_cellPart T ha _, chart_mem_cellPart T hb _]

/-- An inner point lies in a part only with its tetrahedron. -/
theorem mem_of_chart_mem_cellPart {s : Set (Fin T.card)} {t : Fin T.card} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron) (h : T.chart t p ∈ cellPart T s) : t ∈ s := by
  obtain ⟨t', ht', y, hy⟩ := mem_iUnion₂.1 h
  rw [T.chart_of_mem (openTetrahedron_mem_stdSimplex hp)] at hy
  rcases T.cell_injective t t' _ y (card_bary_zero_le
      (DualModel.openTetrahedron_subset_openStar hp)) hy.symm with ⟨rfl, -⟩ | ⟨j, -, -, hj, -⟩
  exacts [ht', absurd hj (hp j).ne']

/-- The centre of a face lies in a part only with one of the tetrahedra at the face. -/
theorem mem_of_faceMap_mem_cellPart {s : Set (Fin T.card)} {a : Fin T.card × Fin 4}
    (h : T.faceMap a 0 ∈ cellPart T s) : a.1 ∈ s ∨ ∃ b, T.mate a = some b ∧ b.1 ∈ s := by
  have hp := faceDiffeo_mem_openStar a.2 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 12)) le_rfl
  obtain ⟨t', ht', y, hy⟩ := mem_iUnion₂.1 h
  rw [faceMap, T.chart_of_mem hp.1] at hy
  rcases T.cell_injective a.1 t' _ y (card_bary_zero_le hp) hy.symm with
    ⟨rfl, -⟩ | ⟨j, j', hm, hj, -⟩
  · exact Or.inl ht'
  · obtain ⟨rfl, -⟩ := eq_of_bary_faceDiffeo_eq_zero (mem_ball_self (by norm_num)) hj
    exact Or.inr ⟨_, hm, ht'⟩

/-- Near the centre of a face a part that holds one tetrahedron at the face and not the other is
that tetrahedron near the face. -/
theorem eventually_mem_cellPart_faceMap [T2Space W] {s : Set (Fin T.card)}
    {a b : Fin T.card × Fin 4} (hab : T.mate a = some b) (ha : a.1 ∉ s) (hb : b.1 ∈ s)
    {U : Set (ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ z in 𝓝 (T.faceMap b 0), z ∈ cellPart T s →
      ∃ w ∈ U, 0 ≤ w.2.2 ∧ z = T.faceMap b w := by
  have hp := faceDiffeo_mem_openStar b.2 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 12)) le_rfl
  have h1 : T.faceMap b 0 ∉ cellPart T (s \ {b.1}) := fun h => by
    rcases mem_of_faceMap_mem_cellPart T h with ⟨-, h'⟩ | ⟨d, hd, h'⟩
    · exact h' rfl
    · rw [T.mate_symm a b hab, Option.some.injEq] at hd
      exact ha (hd ▸ h'.1)
  set ψ : stdSimplex ℝ (Fin 4) → ℝ × ℝ × ℝ := fun y =>
    (faceDiffeo b.2).symm (∑ i, y i • DualModel.vertex i)
  have hψc : Continuous ψ := (faceDiffeo b.2).symm.continuous.comp
    (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)
  have hψ : ∀ y : stdSimplex ℝ (Fin 4), DualModel.bary (faceDiffeo b.2 (ψ y)) = y := fun y => by
    rw [show faceDiffeo b.2 (ψ y) = ∑ i, y i • DualModel.vertex i from
      (faceDiffeo b.2).apply_symm_apply _]
    exact DualModel.bary_combination _ y.2.2
  obtain ⟨U', hU'U, hU'o, hU'0⟩ := _root_.mem_nhds_iff.1 hU
  set Z : Set W := T.cell b.1 '' (ψ ⁻¹' U')ᶜ
  have hZ : IsClosed Z :=
    (((hU'o.preimage hψc).isClosed_compl).isCompact.image (T.cell b.1).continuous).isClosed
  have h2 : T.faceMap b 0 ∉ Z := by
    rintro ⟨y, hy, he⟩
    refine hy ?_
    rw [faceMap, T.chart_of_mem hp.1] at he
    rcases T.cell_injective b.1 b.1 _ y (card_bary_zero_le hp) he.symm with
      ⟨-, rfl⟩ | ⟨j, j', hm, hj, -⟩
    · show ψ _ ∈ U'
      rw [show ψ ⟨DualModel.bary (faceDiffeo b.2 0), hp.1⟩ = 0 from (faceDiffeo b.2).injective
        (DualModel.bary_injective (hψ _))]
      exact hU'0
    · obtain ⟨rfl, -⟩ := eq_of_bary_faceDiffeo_eq_zero (mem_ball_self (by norm_num)) hj
      rw [T.mate_symm a b hab, Option.some.injEq] at hm
      exact absurd hb (congrArg Prod.fst hm ▸ ha)
  filter_upwards [(isClosed_cellPart T _).isOpen_compl.mem_nhds h1, hZ.isOpen_compl.mem_nhds h2]
    with z hz hz' hzs
  obtain ⟨t, ht, y, rfl⟩ := mem_iUnion₂.1 hzs
  obtain rfl : t = b.1 := by
    by_contra hne
    exact hz (mem_iUnion₂.2 ⟨t, ⟨ht, hne⟩, y, rfl⟩)
  refine ⟨ψ y, hU'U (by_contra fun h => hz' ⟨y, h, rfl⟩), ?_, ?_⟩
  · have h := congrFun (hψ y) b.2
    rw [bary_faceDiffeo_self] at h
    linarith [stdSimplex.zero_le y b.2]
  · rw [faceMap, T.chart_of_mem ((hψ y).symm ▸ y.2)]
    exact congrArg _ (Subtype.ext (hψ y)).symm

end Part

open scoped Classical in
/-- A map of the half space into a part, with relatively open image, lifts to an open embedding
into that part. -/
theorem exists_lift_piece {W : Type} [TopologicalSpace W] {R : Set W} (x₀ : R)
    {F : ℝ × ℝ × ℝ → W} {N : Set (ℝ × ℝ × ℝ)}
    (hF : IsEmbedding fun p : {p : ℝ × ℝ × ℝ // p ∈ N ∧ 0 ≤ p.2.2} => F p) {O : Set W}
    (hO : IsOpen O) (hrange : F '' {p | p ∈ N ∧ 0 ≤ p.2.2} = O ∩ R) :
    ∃ J : ℝ × ℝ × ℝ → R, (∀ p ∈ N, 0 ≤ p.2.2 → (J p : W) = F p) ∧
      IsOpenEmbedding fun p : {p : ℝ × ℝ × ℝ // p ∈ N ∧ 0 ≤ p.2.2} => J p := by
  let J : ℝ × ℝ × ℝ → R := fun p => if h : F p ∈ R then ⟨F p, h⟩ else x₀
  have hJ : ∀ p ∈ N, 0 ≤ p.2.2 → (J p : W) = F p := fun p hp h0 => by
    have h : F p ∈ R := (hrange.le ⟨p, ⟨hp, h0⟩, rfl⟩).2
    simp [J, h]
  refine ⟨J, hJ, ⟨IsEmbedding.subtypeVal.of_comp_iff.1 ?_, ?_⟩⟩
  · convert hF using 1
    exact funext fun p => hJ p p.2.1 p.2.2
  · convert hO.preimage (continuous_subtype_val : Continuous ((↑) : R → W)) using 1
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      show (J p : W) ∈ O
      rw [hJ p p.2.1 p.2.2]
      exact (hrange.le ⟨p, p.2, rfl⟩).1
    · intro hy
      obtain ⟨p, hp, hpy⟩ := hrange.ge ⟨hy, y.2⟩
      exact ⟨⟨p, hp⟩, Subtype.ext ((hJ p hp.1 hp.2).trans hpy)⟩

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- A local diffeomorphism of space is one near the point. -/
theorem eventually_isLocalDiffeomorphAt_space {G : ℝ × ℝ × ℝ → V.carrier}
    (hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ G 0) :
    ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ G w := by
  obtain ⟨Φ, h0, hΦ⟩ := hG
  filter_upwards [Φ.open_source.mem_nhds h0] with w hw
  exact ⟨Φ, hw, hΦ⟩

/-- The target at a free face outside the kept part. -/
theorem exists_collar_target {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    {c : EuclideanHalfSpace 1 × F → V.carrier} (hc : IsOpenEmbedding c)
    (hcB : ∀ q, c q ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔ q.1.1 0 = 0) {g : ℝ × ℝ → F}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0) {kept : Set (Fin T.card)}
    {a : Fin T.card × Fin 4} (ha : T.mate a = none) (hka : a.1 ∉ kept)
    (hev : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      T.chart a.1 (inward a.2 z.1 z.2 0) = c (Manifold.halfLineMk 0, g z)) :
    ∃ (J : ℝ × ℝ × ℝ → cellPart T keptᶜ) (N : Set (ℝ × ℝ × ℝ)), IsOpen N ∧ (0 : ℝ × ℝ × ℝ) ∈ N ∧
      IsOpenEmbedding (fun p : {p : ℝ × ℝ × ℝ // p ∈ N ∧ 0 ≤ p.2.2} => J p) ∧
      (∀ p ∈ N, 0 ≤ p.2.2 →
        ((J p : V.carrier) ∈ (𝓡∂ (2 + 1)).boundary V.carrier ∪ cellPart T kept ↔ p.2.2 = 0)) ∧
      (∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), p.2.2 = 0 → T.faceMap a p = J p) ∧
      ∀ p ∈ N, 0 ≤ p.2.2 → (J p : V.carrier) = collarChart c g p := by
  obtain ⟨N₀, hN₀, hN₀0, hj⟩ := exists_isOpenEmbedding_collarChart hc hg
  set x := collarChart c g 0
  have hx : T.faceMap a 0 = x := hev.self_of_nhds
  have hxC : x ∉ cellPart T kept := fun h => by
    rcases mem_of_faceMap_mem_cellPart T (hx ▸ h) with h | ⟨b, hb, -⟩
    · exact hka h
    · simp [ha] at hb
  obtain ⟨N₁, hN₁, hN₁eq⟩ := isOpen_induced_iff.1
    ((isClosed_cellPart T kept).isOpen_compl.preimage hj.continuous)
  set N := N₀ ∩ N₁
  have hmem : ∀ p ∈ N, 0 ≤ p.2.2 → collarChart c g p ∉ cellPart T kept := fun p hp h0 =>
    (Set.ext_iff.1 hN₁eq ⟨p, hp.1, h0⟩).1 hp.2
  have hN0 : (0 : ℝ × ℝ × ℝ) ∈ N := ⟨hN₀0, (Set.ext_iff.1 hN₁eq ⟨0, hN₀0, le_rfl⟩).2 hxC⟩
  have hsub : ∀ p ∈ N, 0 ≤ p.2.2 → collarChart c g p ∈ cellPart T keptᶜ := fun p hp h0 =>
    ((cellPart_union_compl T kept).ge (mem_univ _)).resolve_right (hmem p hp h0)
  let i : {p : ℝ × ℝ × ℝ // p ∈ N ∧ 0 ≤ p.2.2} → {p : ℝ × ℝ × ℝ // p ∈ N₀ ∧ 0 ≤ p.2.2} :=
    fun p => ⟨p, p.2.1.1, p.2.2⟩
  have hi : IsOpenEmbedding i := by
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 IsEmbedding.subtypeVal, ?_⟩
    convert hN₁.preimage (continuous_subtype_val (p := fun p : ℝ × ℝ × ℝ => p ∈ N₀ ∧ 0 ≤ p.2.2))
      using 1
    ext p
    exact ⟨fun ⟨q, hq⟩ => hq ▸ q.2.1.2, fun hp => ⟨⟨p, ⟨p.2.1, hp⟩, p.2.2⟩, rfl⟩⟩
  obtain ⟨J, hJ, hJo⟩ := exists_lift_piece (R := cellPart T keptᶜ)
    (x₀ := ⟨_, chart_mem_cellPart T (s := keptᶜ) hka 0⟩) (F := collarChart c g) (N := N)
    (hj.comp hi).isEmbedding (hj.comp hi).isOpen_range (by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨⟨p, hp⟩, rfl⟩, hsub p hp.1 hp.2⟩
      · rintro ⟨⟨p, rfl⟩, -⟩
        exact ⟨p, p.2, rfl⟩)
  refine ⟨J, N, hN₀.inter hN₁, hN0, hJo, fun p hp h0 => ?_, ?_, hJ⟩
  · rw [hJ p hp h0]
    have hb := hcB (Manifold.halfLineMk p.2.2, g (p.1, p.2.1))
    rw [show (Manifold.halfLineMk p.2.2).1 0 = p.2.2 from
      Manifold.halfLineCoord_mk_of_nonneg h0] at hb
    exact ⟨fun h => hb.1 (h.resolve_right (hmem p hp h0)), fun h => Or.inl (hb.2 h)⟩
  · filter_upwards [(hN₀.inter hN₁).mem_nhds hN0,
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt.tendsto.eventually
        (show ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), _ from hev)] with p hp he h0
    rw [hJ p hp h0.ge, faceMap, faceDiffeo_apply, collarChart, h0]
    exact he

/-- The target at a face between a kept tetrahedron and another one. -/
theorem exists_join_target {kept : Set (Fin T.card)} {a b : Fin T.card × Fin 4}
    (hab : T.mate a = some b) (hka : a.1 ∉ kept) (hkb : b.1 ∈ kept)
    {G : ℝ × ℝ × ℝ → V.carrier} (hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ G 0)
    (hev : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), (0 ≤ w.2.2 → T.faceMap b w = G w) ∧
      (w.2.2 ≤ 0 → G w ∈ cellPart T keptᶜ)) :
    ∃ (J : ℝ × ℝ × ℝ → cellPart T keptᶜ) (N : Set (ℝ × ℝ × ℝ)), IsOpen N ∧ (0 : ℝ × ℝ × ℝ) ∈ N ∧
      IsOpenEmbedding (fun p : {p : ℝ × ℝ × ℝ // p ∈ N ∧ 0 ≤ p.2.2} => J p) ∧
      (∀ p ∈ N, 0 ≤ p.2.2 →
        ((J p : V.carrier) ∈ (𝓡∂ (2 + 1)).boundary V.carrier ∪ cellPart T kept ↔ p.2.2 = 0)) ∧
      (∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), p.2.2 = 0 → T.faceMap a p = J p) ∧
      ∀ p ∈ N, 0 ≤ p.2.2 → (J p : V.carrier) = G (p.1, p.2.1, -p.2.2) := by
  obtain ⟨Φ, h0, hΦ⟩ := hG
  obtain ⟨W₀, hW₀, hW₀o, hW₀0⟩ := _root_.eventually_nhds_iff.1 hev
  set W₁ := W₀ ∩ ball 0 (1 / 12) ∩ Φ.source
  have hW₁o : IsOpen W₁ := (hW₀o.inter isOpen_ball).inter Φ.open_source
  have hW₁0 : (0 : ℝ × ℝ × ℝ) ∈ W₁ := ⟨⟨hW₀0, mem_ball_self (by norm_num)⟩, h0⟩
  obtain ⟨Z, hZ, hZo, hZy⟩ := _root_.eventually_nhds_iff.1
    (eventually_mem_cellPart_faceMap T hab hka hkb (hW₁o.mem_nhds hW₁0))
  have hG0 : T.faceMap b 0 = Φ 0 := ((hW₀ 0 hW₀0).1 le_rfl).trans (hΦ h0)
  set N' := W₁ ∩ (Φ.source ∩ Φ ⁻¹' Z)
  have hN'o : IsOpen N' := hW₁o.inter
    (Φ.toOpenPartialHomeomorph.isOpen_inter_preimage hZo)
  have hN'0 : (0 : ℝ × ℝ × ℝ) ∈ N' := ⟨hW₁0, h0, by rwa [mem_preimage, ← hG0]⟩
  set N := reflectDiffeo ⁻¹' N'
  have hR : ∀ p : ℝ × ℝ × ℝ, reflectDiffeo p = (p.1, p.2.1, -p.2.2) := fun p => rfl
  have hNo : IsOpen N := hN'o.preimage reflectDiffeo.continuous
  have hN0 : (0 : ℝ × ℝ × ℝ) ∈ N := by
    show reflectDiffeo 0 ∈ N'
    rwa [show reflectDiffeo (0 : ℝ × ℝ × ℝ) = 0 by simp [hR]]
  have hwR : ∀ w ∈ N', G w ∈ cellPart T keptᶜ ↔ w.2.2 ≤ 0 := fun w hw => by
    refine ⟨fun h => not_lt.1 fun hs => ?_, (hW₀ w hw.1.1.1).2⟩
    rw [← (hW₀ w hw.1.1.1).1 hs.le] at h
    exact mem_of_chart_mem_cellPart T (faceDiffeo_mem_openTetrahedron b.2 hw.1.1.2 hs) h hkb
  have hwC : ∀ w ∈ N', G w ∈ cellPart T kept → 0 ≤ w.2.2 := fun w hw h => by
    obtain ⟨w', hw', hs, he⟩ := hZ (G w) (by rw [hΦ hw.1.2]; exact hw.2.2) h
    rw [(hW₀ w' hw'.1.1).1 hs, hΦ hw.1.2, hΦ hw'.2] at he
    exact Φ.injOn hw.1.2 hw'.2 he ▸ hs
  have hemb : IsEmbedding fun p : {p : ℝ × ℝ × ℝ // p ∈ N ∧ 0 ≤ p.2.2} =>
      G (p.1.1, p.1.2.1, -p.1.2.2) := by
    let i : {p : ℝ × ℝ × ℝ // p ∈ N ∧ 0 ≤ p.2.2} → Φ.source := fun p =>
      ⟨reflectDiffeo p.1, p.2.1.1.2⟩
    have hi : IsEmbedding i :=
      IsEmbedding.subtypeVal.of_comp_iff.1
        (reflectDiffeo.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)
    exact (congrArg IsEmbedding (funext fun p => (hΦ p.2.1.1.2).symm)).mp
      (Φ.toOpenPartialHomeomorph.isOpenEmbedding_restrict.isEmbedding.comp hi)
  obtain ⟨J, hJ, hJo⟩ := exists_lift_piece (R := cellPart T keptᶜ)
    (x₀ := ⟨_, chart_mem_cellPart T (s := keptᶜ) hka 0⟩) (F := fun p => G (p.1, p.2.1, -p.2.2))
    hemb (O := Φ '' N')
    (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hN'o fun w hw => hw.1.2) (by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨_, hp.1, (hΦ hp.1.1.2).symm⟩,
          (hwR (reflectDiffeo p) hp.1).2 (show -p.2.2 ≤ 0 by linarith [hp.2])⟩
      · rintro ⟨⟨w, hw, rfl⟩, hy⟩
        rw [← hΦ hw.1.2] at hy
        refine ⟨reflectDiffeo w, ⟨?_, show 0 ≤ -w.2.2 by linarith [(hwR w hw).1 hy]⟩, ?_⟩
        · show reflectDiffeo (reflectDiffeo w) ∈ N'
          simpa [hR] using hw
        · simpa [hR] using hΦ hw.1.2)
  refine ⟨J, N, hNo, hN0, hJo, fun p hp hs => ?_, ?_, hJ⟩
  · rw [hJ p hp hs]
    have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ G (p.1, p.2.1, -p.2.2) :=
      ⟨Φ, hp.1.2, hΦ⟩
    have hint : (𝓡∂ 3).IsInteriorPoint (G (p.1, p.2.1, -p.2.2)) :=
      (hd.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
    refine ⟨fun h => ?_, fun h => Or.inr ?_⟩
    · have hnb : G (p.1, p.2.1, -p.2.2) ∉ (𝓡∂ (2 + 1)).boundary V.carrier := fun hb =>
        (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb hint
      have := hwC (reflectDiffeo p) hp (h.resolve_left hnb)
      rw [hR] at this
      linarith [show p.2.2 ≤ 0 by linarith [this]]
    · rw [← (hW₀ (p.1, p.2.1, -p.2.2) hp.1.1.1).1 (by simp [h])]
      exact chart_mem_cellPart T hkb _
  · filter_upwards [hNo.mem_nhds hN0] with p hp hs
    rw [hJ p hp hs.ge, ← (hW₀ (p.1, p.2.1, -p.2.2) hp.1.1.1).1 (by simp [hs])]
    have e : (p.1, p.2.1, -p.2.2) = p := Prod.ext rfl (Prod.ext rfl (by simp [hs]))
    have hb : p ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) := e ▸ hp.1.1.2
    rw [e]
    exact faceMap_mate hab hb hs

end FieldTheoryResults.Orbifold
