import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Fields
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict

/-!
# Linked moves

Let `s` be a function of the graphs off finitely many points that does not change under small
moves. Two moves of a disc are linked for a graph when `s` takes equal values on the graph moved
by them, after one more tiny push at each of the points, for all pushes in general position. So
linked moves compose, although the graph moved by an intermediate move may pass through the
points.

## Main definitions

* `BordismPresentation.StringNets.IsMoveInvariant`: invariance under small moves.
* `BordismPresentation.StringNets.IsPush`: tiny translations at finitely many points.
* `BordismPresentation.StringNets.Linked`: linked moves.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold NNReal

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {M : Type w} {P : Set S} {h : ℂ → S}

/-- The vertices and one interior point of every edge: a set with at most one of them holds at
most one vertex and no whole edge. -/
def markers (G : GraphData C S) : Set S :=
  range G.vertex ∪ range fun e => G.edge e (1 / 2)

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
theorem markers_mapData (φ : S → S) (G : GraphData C S) :
    markers (mapData φ G) = φ '' markers G := by
  simp only [markers, image_union, ← range_comp]
  rfl

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
theorem markers_subset_support (G : GraphData C S) : markers G ⊆ G.support := by
  rintro x (hx | ⟨e, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ (by constructor <;> norm_num)⟩)

theorem colouredGraph_ext {U : Set S} {G G' : ColouredGraph C σ U}
    (e : G.toGraphData = G'.toGraphData) : G = G' := by
  cases G
  cases G'
  cases e
  rfl

/-- `s` does not change under a small move inside the disc with at most one marker in it, and no
vertex at a point of `P`: around every point of the disc there are arbitrarily small such
places. -/
def IsMoveInvariant (σ : SurfaceOrientation S) (P : Set S) (h : ℂ → S)
    (s : ColouredGraph C σ Pᶜ → M) : Prop :=
  ∀ z ∈ unitSquare, ∀ O ∈ 𝓝 (h z), ∃ K ∈ 𝓝 (h z), ∃ V ∈ 𝓝 (h z), K ⊆ V ∧ V ⊆ O ∧
    (h z ∉ P → Disjoint V P) ∧
    ∀ φ : S ≃ₜ S, IsSurfaceAut σ φ → (∀ x ∉ K, φ x = x) →
      (∀ x ∉ h '' openUnitSquare, φ x = x) → ∀ G G' : ColouredGraph C σ Pᶜ,
      (markers G.toGraphData ∩ V).Subsingleton →
      (h z ∈ P → Disjoint (range G.vertex) V) →
      G'.toGraphData = mapData φ G.toGraphData → s G = s G'

/-- A pair of invariant functions is invariant. -/
theorem IsMoveInvariant.prod {M' : Type*} {s : ColouredGraph C σ Pᶜ → M}
    {s' : ColouredGraph C σ Pᶜ → M'} (h₁ : IsMoveInvariant σ P h s)
    (h₂ : IsMoveInvariant σ P h s') : IsMoveInvariant σ P h fun G => (s G, s' G) := by
  intro z hz O hO
  obtain ⟨K, hK, V, hV, hKV, hVO, hVP, hs⟩ := h₁ z hz O hO
  obtain ⟨K', hK', V', hV', hKV', hVO', hVP', hs'⟩ := h₂ z hz O hO
  refine ⟨K ∩ K', Filter.inter_mem hK hK', V ∪ V', Filter.mem_of_superset hV subset_union_left,
    inter_subset_left.trans (hKV.trans subset_union_left), union_subset hVO hVO',
    fun hzP => disjoint_union_left.2 ⟨hVP hzP, hVP' hzP⟩,
    fun φ hφ hfix hfixd G G' hsub hvert hG' => Prod.ext ?_ ?_⟩
  · exact hs φ hφ (fun x hx => hfix x fun hm => hx hm.1) hfixd G G'
      (hsub.anti (inter_subset_inter_right _ subset_union_left))
      (fun hzP => (hvert hzP).mono_right subset_union_left) hG'
  · exact hs' φ hφ (fun x hx => hfix x fun hm => hx hm.2) hfixd G G'
      (hsub.anti (inter_subset_inter_right _ subset_union_right))
      (fun hzP => (hvert hzP).mono_right subset_union_right) hG'

/-- The points of the square over `P`. -/
abbrev punctures (h : ℂ → S) (P : Set S) : Set ℂ :=
  unitSquare ∩ h ⁻¹' P

/-- A move that carries `p - v` to `p` for every point `p` of `Z` and fixes what is `ρ` away from
all of them. -/
structure IsPush (Z : Set ℂ) (ρ : ℝ) (v : ℂ) (T : ℂ ≃ₜ ℂ) : Prop where
  aut : IsPlaneAut T
  push : ∀ p ∈ Z, T (p - v) = p
  near : ∀ x, T x ≠ x → ∃ p ∈ Z, boxDist p x < ρ ∧ boxDist p (T x) < ρ

/-- The moves `F` and `F'` are linked for `G` under `s`. -/
def Linked (s : ColouredGraph C σ Pᶜ → M) (h : ℂ → S) (G : ColouredGraph C σ Pᶜ)
    (F F' : ℂ ≃ₜ ℂ) : Prop :=
  ∃ ρ₀ > (0 : ℝ), ∃ E : Set ℂ, IsClosed E ∧ interior E = ∅ ∧
    ∀ ρ ∈ Ioo (0 : ℝ) ρ₀, ∀ (v : ℂ) (T : ℂ ≃ₜ ℂ), IsPush (punctures h P) ρ v T →
      (∀ p ∈ punctures h P, p - v ∉ E) → ∀ G₁ G₂ : ColouredGraph C σ Pᶜ,
        G₁.toGraphData = mapData (discMap h (F.trans T)) G.toGraphData →
        G₂.toGraphData = mapData (discMap h (F'.trans T)) G.toGraphData → s G₁ = s G₂

theorem Linked.refl (s : ColouredGraph C σ Pᶜ → M) (h : ℂ → S) (G : ColouredGraph C σ Pᶜ)
    (F : ℂ ≃ₜ ℂ) : Linked s h G F F :=
  ⟨1, one_pos, ∅, isClosed_empty, interior_empty, fun _ _ _ _ _ _ _ _ h₁ h₂ =>
    congrArg s (colouredGraph_ext (h₁.trans h₂.symm))⟩

theorem discMap_trans (hd : IsEmbeddedDisc σ univ h) {F : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F)
    (G : ℂ ≃ₜ ℂ) (x : S) : discMap h (F.trans G) x = discMap h G (discMap h F x) := by
  by_cases hxq : x ∈ h '' unitSquare
  · obtain ⟨z, hz, rfl⟩ := hxq
    rw [discMap_apply hd _ hz, discMap_apply hd _ hz, discMap_apply hd _ (hF.mapsTo_unitSquare hz)]
    rfl
  · simp only [discMap_of_notMem hxq]

theorem discMap_refl (hd : IsEmbeddedDisc σ univ h) :
    discMap h (Homeomorph.refl ℂ) = id :=
  funext fun x => by
    by_cases hxq : x ∈ h '' unitSquare
    · obtain ⟨z, hz, rfl⟩ := hxq
      exact discMap_apply hd _ hz
    · exact discMap_of_notMem hxq

theorem mapData_discMap_trans (hd : IsEmbeddedDisc σ univ h) {F : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F)
    (F' : ℂ ≃ₜ ℂ) (G : GraphData C S) :
    mapData (discMap h F') (mapData (discMap h F) G) = mapData (discMap h (F.trans F')) G := by
  rw [show discMap h (F.trans F') = discMap h F' ∘ discMap h F from
    funext (discMap_trans hd hF F')]
  rfl

/-- A push at one point. -/
theorem exists_isPush_singleton {p v : ℂ} {ρ : ℝ}
    (hin : ∀ x, boxDist p x < ρ → x ∈ openUnitSquare) (hre : |v.re| ≤ ρ / 8)
    (him : |v.im| ≤ ρ / 8) :
    ∃ T, IsPush {p} ρ v T := by
  let T : ℂ → ℝ := fun x => max 0 (ρ / 4 + -(1 / 4) * boxDist p x)
  have hT : IsTameFun (1 / 4) T := by
    exact (IsTameFun.const 0).max
      (((isTameFun_boxDist p).const_mul (c := -(1 / 4)) (by norm_num)).const_add (ρ / 4))
  have hzero : ∀ (t : ℝ) x, ρ ≤ boxDist p x → clampTo (T x) t = 0 := fun t x hx => by
    rw [show T x = 0 from max_eq_left (by linarith), clampTo_zero_left]
  obtain ⟨F, hF, hFd, -⟩ := exists_isPlaneAut_disp
    ((IsTameFun.const v.re).clamp hT) ((IsTameFun.const v.im).clamp hT)
    (fun x hx => hzero _ x (not_lt.1 fun h => hx (hin x h)))
    (fun x hx => hzero _ x (not_lt.1 fun h => hx (hin x h)))
  refine ⟨F, hF, fun q hq => ?_, fun x hx => ?_⟩
  · rw [mem_singleton_iff.1 hq, hFd]
    have hd : boxDist p (p - v) ≤ ρ / 8 := by
      simp only [boxDist, Complex.sub_re, Complex.sub_im]
      exact max_le (by simpa using hre) (by simpa using him)
    have hT' : ρ / 8 ≤ T (p - v) := le_max_of_le_right (by linarith [abs_nonneg v.re])
    simp [disp, clampTo_of_abs_le (hre.trans hT'), clampTo_of_abs_le (him.trans hT')]
  · have hfix : ∀ y, ρ ≤ boxDist p y → F y = y := fun y hy => by
      rw [hFd]
      simp [disp, hzero _ y hy]
    refine ⟨p, rfl, not_le.1 fun h => hx (hfix x h), not_le.1 fun h => hx ?_⟩
    exact F.injective (hfix _ h)

variable [T2Space S]

omit [T2Space S] in
/-- A graph off `P` does not meet `P`. -/
theorem disjoint_support_of_compl (G : ColouredGraph C σ Pᶜ) : Disjoint G.support P := by
  rw [Set.disjoint_left]
  rintro _ (⟨i, rfl⟩ | hx) hxP
  · exact G.vertex_mem i hxP
  obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · rw [G.edge_zero] at hxP; exact G.vertex_mem _ hxP
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · rw [G.edge_one] at hxP; exact G.vertex_mem _ hxP
  exact (G.edge_mem e t ⟨h0, h1⟩).1 hxP

/-- The map of the surface of a plane automorphism. -/
theorem exists_surfaceAut_discMap (hd : IsEmbeddedDisc σ univ h) {F : ℂ ≃ₜ ℂ}
    (hF : IsPlaneAut F) : ∃ φ : S ≃ₜ S, IsSurfaceAut σ φ ∧ ⇑φ = discMap h F := by
  obtain ⟨φ, hφ, hin, hout⟩ := exists_discMove hd hF.isSquareMove hF.symm.isSquareMove
  refine ⟨φ, hφ, funext fun x => ?_⟩
  by_cases hx : x ∈ h '' unitSquare
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [hin z hz, discMap_apply hd _ hz]
  · rw [discMap_of_notMem hx, hout x fun hm => hx (image_mono openUnitSquare_subset hm)]

/-- The graph moved by a plane automorphism after which it misses `P`. -/
theorem exists_moved (hd : IsEmbeddedDisc σ univ h) (hP : P.Finite) (G : ColouredGraph C σ Pᶜ)
    {F : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F)
    (hav : ∀ p ∈ punctures h P, h (F.symm p) ∉ G.support) :
    ∃ G' : ColouredGraph C σ Pᶜ,
      G'.toGraphData = mapData (discMap h F) G.toGraphData := by
  obtain ⟨φ, hφ, hφe⟩ := exists_surfaceAut_discMap hd hF
  have hdisj : Disjoint (mapGraph hφ (mapsTo_univ φ univ) (G.ofSubset (subset_univ _))).support
      P := by
    show Disjoint (mapData φ G.toGraphData).support P
    rw [support_mapData, hφe, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxP
    by_cases hxq : x ∈ h '' unitSquare
    · obtain ⟨z, hz, rfl⟩ := hxq
      rw [discMap_apply hd _ hz] at hxP
      exact hav (F z) ⟨hF.mapsTo_unitSquare hz, hxP⟩ (by rwa [F.symm_apply_apply])
    · rw [discMap_of_notMem hxq] at hxP
      exact (disjoint_support_of_compl G).le_bot ⟨hx, hxP⟩
  obtain ⟨G', hG'⟩ := exists_graph_compl _ hP hdisj
  exact ⟨G', by rw [hG', ← hφe]; rfl⟩

theorem isClosed_support (G : ColouredGraph C σ P) : IsClosed G.support :=
  (finite_range _).isClosed.union (isClosed_iUnion_of_finite fun e =>
    (isCompact_Icc.image_of_continuousOn
      (continuousOn_iff_continuous_domRestrict.2 (G.isPLPath e).1)).isClosed)

/-- The part of the square over the graph, moved by `F`. -/
theorem isClosed_moved_preimage (hd : IsEmbeddedDisc σ univ h) (G : ColouredGraph C σ Pᶜ)
    (F : ℂ ≃ₜ ℂ) :
    IsClosed (F '' (unitSquare ∩ h ⁻¹' G.support)) ∧
      interior (F '' (unitSquare ∩ h ⁻¹' G.support)) = ∅ := by
  refine ⟨F.isClosedMap _ ?_, ?_⟩
  · exact (continuousOn_disc hd).preimage_isClosed_of_isClosed isCompact_unitSquare.isClosed
      (isClosed_support G)
  · rw [← F.image_interior, interior_preimage_support_eq_empty G hd, image_empty]

/-- Linked moves compose. -/
theorem Linked.trans (hd : IsEmbeddedDisc σ univ h) (hP : P.Finite)
    {s : ColouredGraph C σ Pᶜ → M} {G : ColouredGraph C σ Pᶜ} {F₁ F₂ F₃ : ℂ ≃ₜ ℂ}
    (hF₂ : IsPlaneAut F₂) (h₁ : Linked s h G F₁ F₂) (h₂ : Linked s h G F₂ F₃) :
    Linked s h G F₁ F₃ := by
  obtain ⟨r, hr, E, hE, hE0, hlink⟩ := h₁
  obtain ⟨r', hr', E', hE', hE'0, hlink'⟩ := h₂
  obtain ⟨hm, hm0⟩ := isClosed_moved_preimage hd G F₂
  refine ⟨min r r', lt_min hr hr', E ∪ E' ∪ F₂ '' (unitSquare ∩ h ⁻¹' G.support),
    (hE.union hE').union hm, ?_, fun ρ hρ v T hT hv G₁ G₃ hG₁ hG₃ => ?_⟩
  · rw [interior_union_isClosed_of_interior_empty (hE.union hE') hm0,
      interior_union_isClosed_of_interior_empty hE hE'0, hE0]
  simp only [mem_union, not_or] at hv
  obtain ⟨G₂, hG₂⟩ := exists_moved hd hP G (hF₂.trans hT.aut) fun p hp hmem => by
    have e : T.symm p = p - v := T.symm_apply_eq.2 (hT.push p hp).symm
    refine (hv p hp).2 ⟨F₂.symm (p - v), ⟨hF₂.symm.mapsTo_unitSquare ?_, ?_⟩,
      F₂.apply_symm_apply _⟩
    · rw [← e]
      exact hT.aut.symm.mapsTo_unitSquare hp.1
    · rw [mem_preimage, ← e]
      exact hmem
  exact (hlink ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩ v T hT (fun p hp => (hv p hp).1.1)
    G₁ G₂ hG₁ hG₂).trans (hlink' ρ ⟨hρ.1, hρ.2.trans_le (min_le_right _ _)⟩ v T hT
      (fun p hp => (hv p hp).1.2) G₂ G₃ hG₂ hG₃)

/-- **One small step links.** `K` and `V` are a place of invariance at `z` away from the other
punctures, and `F'` differs from `F` only over `K`. -/
theorem linked_of_step (hd : IsEmbeddedDisc σ univ h) {s : ColouredGraph C σ Pᶜ → M}
    {G : ColouredGraph C σ Pᶜ} {F F' : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F) (hF' : IsPlaneAut F')
    {z : ℂ} (hz : z ∈ unitSquare) {K V : Set S} (hK : K ∈ 𝓝 (h z)) (hKV : K ⊆ V)
    (hinv : ∀ φ : S ≃ₜ S, IsSurfaceAut σ φ → (∀ x ∉ K, φ x = x) →
      (∀ x ∉ h '' openUnitSquare, φ x = x) →
      ∀ G G' : ColouredGraph C σ Pᶜ, (markers G.toGraphData ∩ V).Subsingleton →
      (h z ∈ P → Disjoint (range G.vertex) V) →
      G'.toGraphData = mapData φ G.toGraphData → s G = s G')
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (haway : ∀ p ∈ punctures h P, p ≠ z → ∀ x ∈ unitSquare, boxDist p x < ρ₁ → h x ∉ V)
    (hstep : ∀ y ∈ unitSquare, h y ∉ K → F' (F.symm y) = y)
    (hsub : (discMap h F '' markers G.toGraphData ∩ V).Subsingleton)
    (hnone : h z ∈ P → Disjoint (discMap h F '' range G.vertex) V) :
    Linked s h G F F' := by
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ x ∈ unitSquare, boxDist z x < r → h x ∈ K := by
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.1 (continuousOn_disc hd z hz hK)
    exact ⟨r / 2, half_pos hr, fun x hx hxd => hr' ⟨Metric.mem_ball.2
      ((dist_le_two_mul_boxDist z x).trans_lt (by linarith)), hx⟩⟩
  refine ⟨min r ρ₁, lt_min hr hρ₁, ∅, isClosed_empty, interior_empty,
    fun ρ hρ v T hT _ G₁ G₂ hG₁ hG₂ => ?_⟩
  have hρr := hρ.2.trans_le (min_le_left _ _)
  have hρ1 := hρ.2.trans_le (min_le_right _ _)
  -- over `V` a push moves only what it keeps over `K`, at a puncture
  have hmove : ∀ x ∈ unitSquare, T x ≠ x → (h x ∈ V ∨ h (T x) ∈ V) →
      h z ∈ P ∧ h x ∈ K ∧ h (T x) ∈ K := by
    intro x hx hne hV
    obtain ⟨p, hp, hpx, hpTx⟩ := hT.near x hne
    rcases eq_or_ne p z with rfl | hpz
    · exact ⟨hp.2, hball x hx (hpx.trans_le hρr.le), hball _ (hT.aut.mapsTo_unitSquare hx)
        (hpTx.trans_le hρr.le)⟩
    · rcases hV with hV | hV
      exacts [absurd hV (haway p hp hpz x hx (hpx.trans hρ1)),
        absurd hV (haway p hp hpz _ (hT.aut.mapsTo_unitSquare hx) (hpTx.trans hρ1))]
  obtain ⟨φ, hφ, hφe⟩ := exists_surfaceAut_discMap hd
    ((hT.aut.symm.trans (hF.symm.trans hF')).trans hT.aut)
  have hfix : ∀ x ∉ K, φ x = x := by
    intro x hx
    rw [hφe]
    by_cases hxq : x ∈ h '' unitSquare
    · obtain ⟨y, hy, rfl⟩ := hxq
      rw [discMap_apply hd _ hy]
      refine congrArg h ?_
      show T (F' (F.symm (T.symm y))) = y
      have hy' := hT.aut.symm.mapsTo_unitSquare hy
      rw [hstep _ hy' ?_, T.apply_symm_apply]
      intro hK'
      refine hx ?_
      by_cases hne : T (T.symm y) = T.symm y
      · rw [T.apply_symm_apply] at hne
        rwa [← hne] at hK'
      · have := (hmove _ hy' hne (Or.inl (hKV hK'))).2.2
        rwa [T.apply_symm_apply] at this
    · exact discMap_of_notMem hxq
  -- a point pushed into `V` lay in `V`
  have key : ∀ x, discMap h (F.trans T) x ∈ V → discMap h F x ∈ V := by
    intro x hV
    rw [discMap_trans hd hF] at hV
    by_cases hxq : discMap h F x ∈ h '' unitSquare
    · obtain ⟨y, hy, hye⟩ := hxq
      rw [← hye, discMap_apply hd _ hy] at hV
      rw [← hye]
      by_cases hne : T y = y
      · rwa [hne] at hV
      · exact hKV (hmove y hy hne (Or.inr hV)).2.1
    · rwa [discMap_of_notMem hxq] at hV
  refine hinv φ hφ hfix (fun x hx => ?_) G₁ G₂ ?_ (fun hzP => ?_) ?_
  · exact hφe ▸ discMap_eq_self hd
      ((hT.aut.symm.trans (hF.symm.trans hF')).trans hT.aut).isSquareMove hx
  · rw [hG₁, markers_mapData]
    rintro _ ⟨⟨x, hx, rfl⟩, hxV⟩ _ ⟨⟨x', hx', rfl⟩, hxV'⟩
    rw [discMap_trans hd hF, discMap_trans hd hF,
      hsub ⟨mem_image_of_mem _ hx, key x hxV⟩ ⟨mem_image_of_mem _ hx', key x' hxV'⟩]
  · have e : range G₁.vertex = discMap h (F.trans T) '' range G.vertex := by
      rw [show range G₁.vertex = range G₁.toGraphData.vertex from rfl, hG₁]
      exact range_comp (discMap h (F.trans T)) G.vertex
    rw [e, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxV
    exact (hnone hzP).le_bot ⟨mem_image_of_mem _ hx, key x hxV⟩
  · rw [hG₂, hG₁, hφe, mapData_discMap_trans hd (hF.trans hT.aut)]
    congr 2
    ext x
    simp

omit [T2Space S] in
theorem finite_punctures (hd : IsEmbeddedDisc σ univ h) (hP : P.Finite) :
    (punctures h P).Finite :=
  (hP.image (invFunOn h unitSquare)).subset fun x hx => ⟨h x, hx.2, invFunOn_disc_eq hd hx.1⟩

/-- A tiny push away from the graphs `Γ i` does not change `s` on any of them. -/
theorem exists_push_eq (hd : IsEmbeddedDisc σ univ h) (hP : P.Finite)
    (hrim : ∀ z ∈ unitSquare, h z ∈ P → z ∈ openUnitSquare)
    {s : ColouredGraph C σ Pᶜ → M} (hinv : IsMoveInvariant σ P h s) {ι : Type*} [Finite ι]
    (Γ : ι → ColouredGraph C σ Pᶜ) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioo (0 : ℝ) ρ₀, ∀ v : ℂ, |v.re| ≤ ρ / 8 → |v.im| ≤ ρ / 8 →
      ∃ T, IsPush (punctures h P) ρ v T ∧ ∀ i, ∃ Δ : ColouredGraph C σ Pᶜ,
        Δ.toGraphData = mapData (discMap h T) (Γ i).toGraphData ∧ s (Γ i) = s Δ := by
  classical
  let Z := (finite_punctures hd hP).toFinset
  have hZ : ∀ {q}, q ∈ Z ↔ q ∈ punctures h P := (finite_punctures hd hP).mem_toFinset
  let A : Set S := ⋃ i, (Γ i).support
  have hA : IsClosed A := isClosed_iUnion_of_finite fun i => isClosed_support (Γ i)
  choose! K hK V hV hKV hVA _ hmove using fun (q : ℂ) (hq : q ∈ punctures h P) =>
    hinv q hq.1 Aᶜ (hA.isOpen_compl.mem_nhds fun hmem => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      exact (disjoint_support_of_compl (Γ i)).le_bot ⟨hi, hq.2⟩)
  have hrad : ∀ q ∈ punctures h P, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, boxDist q x < r →
      x ∈ openUnitSquare ∧ h x ∈ K q ∧ ∀ q' ∈ Z, q' ≠ q → r * 2 ≤ boxDist q q' := by
    intro q hq
    have ho := hrim q hq.1 hq.2
    have hn : ∀ᶠ x in 𝓝 q, x ∈ openUnitSquare ∧ h x ∈ K q :=
      (isOpen_openUnitSquare.eventually_mem ho).and (((continuousOn_disc hd).continuousAt
        (Filter.mem_of_superset (isOpen_openUnitSquare.mem_nhds ho)
          openUnitSquare_subset)).eventually (hK q hq))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hn
    obtain ⟨η, hη, hsep⟩ : ∃ η > (0 : ℝ), ∀ q' ∈ Z, q' ≠ q → η ≤ boxDist q q' := by
      rcases (Z.erase q).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun q' hq' hne =>
          absurd (Finset.mem_erase.2 ⟨hne, hq'⟩) (he ▸ Finset.notMem_empty q')⟩
      · obtain ⟨m, hm, hmin⟩ := (Z.erase q).exists_min_image (boxDist q) hne
        refine ⟨boxDist q m, lt_of_lt_of_le ?_ le_rfl, fun q' hq' hne' =>
          hmin q' (Finset.mem_erase.2 ⟨hne', hq'⟩)⟩
        refine (boxDist_nonneg q m).lt_of_ne' fun e => (Finset.mem_erase.1 hm).1 ?_
        exact dist_le_zero.1 ((dist_le_two_mul_boxDist q m).trans (by linarith))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (δ / 2) (η / 2) by positivity)]
      with r hr x hx
    have h1 := hball (y := x) ((dist_le_two_mul_boxDist q x).trans_lt (by
      linarith [hr.2.trans_le (min_le_left _ _)]))
    exact ⟨h1.1, h1.2, fun q' hq' hne' => by
      linarith [hsep q' hq' hne', hr.2.trans_le (min_le_right _ _)]⟩
  obtain ⟨r, hr0, hr⟩ := (((Z.eventually_all).2 fun q hq => hrad q (hZ.1 hq)).and
    self_mem_nhdsWithin).exists.imp fun r hr => And.intro hr.2 hr.1
  refine ⟨r, hr0, fun ρ hρ v hre him => ?_⟩
  have hball : ∀ q ∈ Z, ∀ x, boxDist q x < ρ → x ∈ openUnitSquare ∧ h x ∈ K q := fun q hq x hx =>
    ⟨(hr q hq x (hx.trans hρ.2)).1, (hr q hq x (hx.trans hρ.2)).2.1⟩
  have hsep : ∀ q ∈ Z, ∀ q' ∈ Z, q' ≠ q → ρ * 2 ≤ boxDist q q' := fun q hq q' hq' hne =>
    le_trans (by linarith [hρ.2]) ((hr q hq q (by simpa [boxDist] using hr0)).2.2 q' hq' hne)
  suffices h : ∀ Z' ⊆ Z, ∃ T, IsPush (↑Z') ρ v T ∧ ∀ i, ∃ Δ : ColouredGraph C σ Pᶜ,
      Δ.toGraphData = mapData (discMap h T) (Γ i).toGraphData ∧ s (Γ i) = s Δ by
    obtain ⟨T, hT, hT'⟩ := h Z subset_rfl
    exact ⟨T, (finite_punctures hd hP).coe_toFinset ▸ hT, hT'⟩
  intro Z'
  induction Z' using Finset.induction_on with
  | empty =>
    refine fun _ => ⟨Homeomorph.refl ℂ, ⟨IsPlaneAut.refl, by simp, fun x hx => absurd rfl hx⟩,
      fun i => ⟨Γ i, ?_, rfl⟩⟩
    rw [discMap_refl hd]
    rfl
  | @insert q Z' hqZ' ih =>
    intro hsub
    obtain ⟨hq, hsub'⟩ := Finset.insert_subset_iff.1 hsub
    obtain ⟨T, hT, hΓ⟩ := ih hsub'
    obtain ⟨U, hU⟩ := exists_isPush_singleton (fun x hx => (hball q hq x hx).1) hre him
    have hfar : ∀ q' ∈ Z', ∀ x, boxDist q' x < ρ → ¬ boxDist q x < ρ := fun q' hq' x hx hx' => by
      have := hsep q hq q' (hsub' hq') fun e => hqZ' (e ▸ hq')
      linarith [boxDist_triangle q x q', boxDist_comm x q']
    have hUfix : ∀ q' ∈ Z', ∀ x, boxDist q' x < ρ → U x = x := fun q' hq' x hx => by
      by_contra hne
      obtain ⟨_, rfl, h1, -⟩ := hU.near x hne
      exact hfar q' hq' x hx h1
    have hρ0 : 0 < ρ := hρ.1
    refine ⟨T.trans U, ⟨hT.aut.trans hU.aut, fun p hp => ?_, fun x hx => ?_⟩, fun i => ?_⟩
    · simp only [Homeomorph.trans_apply]
      rw [Finset.coe_insert] at hp
      rcases hp with rfl | hp
      · have hTq : T (p - v) = p - v := by
          by_contra hne
          obtain ⟨q', hq', h1, -⟩ := hT.near _ hne
          refine hfar q' hq' _ h1 (lt_of_le_of_lt ?_ (show ρ / 8 < ρ by linarith))
          simp only [boxDist, Complex.sub_re, Complex.sub_im]
          exact max_le (by simpa using hre) (by simpa using him)
        rw [hTq, hU.push p rfl]
      · rw [hT.push p hp, hUfix p hp p (by simpa [boxDist] using hρ0)]
    · rw [Finset.coe_insert]
      by_cases hTx : T x = x
      · rw [Homeomorph.trans_apply, hTx] at hx ⊢
        obtain ⟨_, rfl, h1⟩ := hU.near x hx
        exact ⟨_, mem_insert _ _, h1⟩
      · obtain ⟨q', hq', h1, h2⟩ := hT.near x hTx
        rw [Homeomorph.trans_apply, hUfix q' hq' _ h2]
        exact ⟨q', mem_insert_of_mem _ hq', h1, h2⟩
    -- neither push meets the graph
    have hmiss : ∀ {W : ℂ ≃ₜ ℂ}, (∀ y, W y ≠ y → ∃ q' ∈ Z, boxDist q' y < ρ) →
        ∀ x ∈ (Γ i).support, discMap h W x = x := by
      intro W hW x hx
      by_cases hxq : x ∈ h '' unitSquare
      · obtain ⟨y, hy, rfl⟩ := hxq
        rw [discMap_apply hd _ hy]
        by_contra hne
        obtain ⟨q', hq', hyd⟩ := hW y fun e => hne (by rw [e])
        exact hVA q' (hZ.1 hq') (hKV q' (hZ.1 hq') (hball q' hq' y hyd).2)
          (mem_iUnion.2 ⟨i, hx⟩)
      · exact discMap_of_notMem hxq
    have hTi := hmiss fun y hy => by
      obtain ⟨q', hq', h1, -⟩ := hT.near y hy
      exact ⟨q', hsub' hq', h1⟩
    have hUi := hmiss fun y hy => by
      obtain ⟨q', rfl, h1, -⟩ := hU.near y hy
      exact ⟨q', hq, h1⟩
    obtain ⟨Δ, hΔ, hΔs⟩ := hΓ i
    obtain ⟨φ, hφ, hφe⟩ := exists_surfaceAut_discMap hd hU.aut
    have hsupp : Δ.support = (Γ i).support := by
      show Δ.toGraphData.support = _
      rw [hΔ, support_mapData, image_congr hTi, image_id']
    obtain ⟨Δ', hΔ'⟩ := exists_graph_compl
      (mapGraph hφ (mapsTo_univ φ univ) (Δ.ofSubset (subset_univ _))) hP (by
        show Disjoint (mapData φ Δ.toGraphData).support P
        rw [support_mapData, hφe, show Δ.toGraphData.support = Δ.support from rfl, hsupp,
          image_congr hUi, image_id']
        exact disjoint_support_of_compl (Γ i))
    have hnone : Disjoint (markers Δ.toGraphData) (V q) := by
      rw [Set.disjoint_left]
      intro x hx hxV
      exact hVA q (hZ.1 hq) hxV
        (mem_iUnion.2 ⟨i, hsupp ▸ markers_subset_support Δ.toGraphData hx⟩)
    refine ⟨Δ', ?_, hΔs.trans (hmove q (hZ.1 hq) φ hφ (fun x hx => ?_)
      (fun x hx => hφe ▸ discMap_eq_self hd hU.aut.isSquareMove hx) Δ Δ'
      (by rw [hnone.inter_eq]; exact subsingleton_empty)
      (fun _ => hnone.mono_left subset_union_left) hΔ')⟩
    · rw [hΔ']
      show mapData φ Δ.toGraphData = _
      rw [hΔ, hφe, mapData_discMap_trans hd hT.aut]
    · rw [hφe]
      by_cases hxq : x ∈ h '' unitSquare
      · obtain ⟨y, hy, rfl⟩ := hxq
        rw [discMap_apply hd _ hy]
        by_contra hne
        obtain ⟨_, rfl, h1, -⟩ := hU.near y fun e => hne (by rw [e])
        exact hx (hball _ hq y h1).2
      · exact discMap_of_notMem hxq

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [T2Space S] in
/-- Finitely many closed sets without inner points have a union without inner points. -/
theorem interior_biUnion_eq_empty {α X : Type*} [TopologicalSpace X] (Z : Finset α)
    {E : α → Set X} (hE : ∀ a ∈ Z, IsClosed (E a) ∧ interior (E a) = ∅) :
    IsClosed (⋃ a ∈ Z, E a) ∧ interior (⋃ a ∈ Z, E a) = ∅ := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a Z _ ih =>
    obtain ⟨ha, hZ⟩ := Finset.forall_mem_insert .. |>.1 hE
    rw [Finset.set_biUnion_insert]
    exact ⟨ha.1.union (ih hZ).1,
      by rw [interior_union_isClosed_of_interior_empty ha.1 (ih hZ).2, ha.2]⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [T2Space S] in
/-- A small translation carries finitely many points out of a closed set without inner points. -/
theorem exists_generic_translation (Z : Finset ℂ) {E : Set ℂ} (hE : IsClosed E)
    (hE0 : interior E = ∅) {r : ℝ} (hr : 0 < r) : ∃ v : ℂ, ‖v‖ < r ∧ ∀ p ∈ Z, p - v ∉ E := by
  have h := (interior_biUnion_eq_empty Z (E := fun p => (fun v => p - v) ⁻¹' E) fun p _ => by
    refine ⟨hE.preimage (by fun_prop), ?_⟩
    show interior (Homeomorph.subLeft p ⁻¹' E) = ∅
    rw [← (Homeomorph.subLeft p).preimage_interior, hE0, preimage_empty]).2
  by_contra hcon
  push Not at hcon
  have hb : Metric.ball (0 : ℂ) r ⊆ interior (⋃ p ∈ Z, (fun v => p - v) ⁻¹' E) :=
      interior_maximal (fun v hv => by
    obtain ⟨p, hp, hpv⟩ := hcon v (by simpa using hv)
    exact mem_iUnion₂.2 ⟨p, hp, hpv⟩) Metric.isOpen_ball
  rw [h] at hb
  exact hb (Metric.mem_ball_self hr)

/-- **Linked moves have equal values.** -/
theorem Linked.eq (hd : IsEmbeddedDisc σ univ h) (hP : P.Finite)
    (hrim : ∀ z ∈ unitSquare, h z ∈ P → z ∈ openUnitSquare)
    {s : ColouredGraph C σ Pᶜ → M} (hinv : IsMoveInvariant σ P h s) {G : ColouredGraph C σ Pᶜ}
    {F F' : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F) (hF' : IsPlaneAut F') (hl : Linked s h G F F')
    (G₁ G₂ : ColouredGraph C σ Pᶜ)
    (hG₁ : G₁.toGraphData = mapData (discMap h F) G.toGraphData)
    (hG₂ : G₂.toGraphData = mapData (discMap h F') G.toGraphData) : s G₁ = s G₂ := by
  classical
  obtain ⟨r, hr, E, hE, hE0, hlink⟩ := hl
  obtain ⟨r', hr', hpush⟩ := exists_push_eq hd hP hrim hinv ![G₁, G₂]
  let ρ := min r r' / 2
  have hρ0 : 0 < ρ := half_pos (lt_min hr hr')
  have hρ : ρ < min r r' := half_lt_self (lt_min hr hr')
  obtain ⟨v, hv, hvE⟩ := exists_generic_translation (finite_punctures hd hP).toFinset hE hE0
    (show 0 < ρ / 8 by positivity)
  obtain ⟨T, hT, hΔ⟩ := hpush ρ ⟨hρ0, hρ.trans_le (min_le_right _ _)⟩ v
    ((Complex.abs_re_le_norm v).trans hv.le) ((Complex.abs_im_le_norm v).trans hv.le)
  obtain ⟨Δ₁, hΔ₁, e₁⟩ := hΔ 0
  obtain ⟨Δ₂, hΔ₂, e₂⟩ := hΔ 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hΔ₁ e₁ hΔ₂ e₂
  rw [e₁, e₂]
  refine hlink ρ ⟨hρ0, hρ.trans_le (min_le_left _ _)⟩ v T hT
    (fun p hp => hvE p ((finite_punctures hd hP).mem_toFinset.2 hp)) Δ₁ Δ₂ ?_ ?_
  · rw [hΔ₁, hG₁, mapData_discMap_trans hd hF]
  · rw [hΔ₂, hG₂, mapData_discMap_trans hd hF']

/-- **A move linked with the identity**, followed by a tiny push, keeps `s` on finitely many
graphs and carries them off the punctures. -/
theorem exists_linked_eq (hd : IsEmbeddedDisc σ univ h) (hP : P.Finite)
    (hrim : ∀ z ∈ unitSquare, h z ∈ P → z ∈ openUnitSquare)
    {s : ColouredGraph C σ Pᶜ → M} (hinv : IsMoveInvariant σ P h s) {ι : Type*} [Finite ι]
    (G : ι → ColouredGraph C σ Pᶜ) {F : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F)
    (hl : ∀ i, Linked s h (G i) (Homeomorph.refl ℂ) F) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ Ioo (0 : ℝ) ε, ∃ (v : ℂ) (T : ℂ ≃ₜ ℂ), IsPush (punctures h P) ρ v T ∧
      ∀ i, ∃ Δ : ColouredGraph C σ Pᶜ,
        Δ.toGraphData = mapData (discMap h (F.trans T)) (G i).toGraphData ∧ s (G i) = s Δ := by
  classical
  cases nonempty_fintype ι
  choose r hr E hE hE0 hlink using hl
  obtain ⟨r₀, hr₀, hrle⟩ : ∃ r₀ > (0 : ℝ), ∀ i, r₀ ≤ r i := by
    rcases isEmpty_or_nonempty ι with h0 | h0
    · exact ⟨1, one_pos, fun i => h0.elim i⟩
    · obtain ⟨m, hm⟩ := Finite.exists_min r
      exact ⟨r m, hr m, hm⟩
  obtain ⟨r', hr', hpush⟩ := exists_push_eq hd hP hrim hinv G
  let ρ := min ε (min r₀ r') / 2
  have hρ0 : 0 < ρ := half_pos (lt_min hε (lt_min hr₀ hr'))
  have hρ : ρ < min ε (min r₀ r') := half_lt_self (lt_min hε (lt_min hr₀ hr'))
  have hD := interior_biUnion_eq_empty (Finset.univ : Finset ι)
    (E := fun i => E i ∪ F '' (unitSquare ∩ h ⁻¹' (G i).support)) fun i _ => by
      obtain ⟨h1, h2⟩ := isClosed_moved_preimage hd (G i) F
      exact ⟨(hE i).union h1,
        by rw [interior_union_isClosed_of_interior_empty (hE i) h2, hE0 i]⟩
  obtain ⟨v, hv, hvE⟩ := exists_generic_translation (finite_punctures hd hP).toFinset hD.1 hD.2
    (show 0 < ρ / 8 by positivity)
  obtain ⟨T, hT, hΔ⟩ := hpush ρ ⟨hρ0, hρ.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ v
    ((Complex.abs_re_le_norm v).trans hv.le) ((Complex.abs_im_le_norm v).trans hv.le)
  refine ⟨ρ, ⟨hρ0, hρ.trans_le (min_le_left _ _)⟩, v, T, hT, fun i => ?_⟩
  have hav : ∀ p ∈ punctures h P, p - v ∉ E i ∧ p - v ∉ F '' (unitSquare ∩ h ⁻¹' (G i).support) :=
    fun p hp => by
      have := hvE p ((finite_punctures hd hP).mem_toFinset.2 hp)
      simp only [mem_iUnion, not_exists, mem_union, not_or] at this
      exact this i (Finset.mem_univ i)
  obtain ⟨Δ₀, hΔ₀, e₀⟩ := hΔ i
  obtain ⟨Δ, hΔi⟩ := exists_moved hd hP (G i) (hF.trans hT.aut) fun p hp hmem => by
    have e : T.symm p = p - v := T.symm_apply_eq.2 (hT.push p hp).symm
    refine (hav p hp).2 ⟨F.symm (p - v), ⟨hF.symm.mapsTo_unitSquare ?_, ?_⟩, F.apply_symm_apply _⟩
    · rw [← e]
      exact hT.aut.symm.mapsTo_unitSquare hp.1
    · rw [mem_preimage, ← e]
      exact hmem
  refine ⟨Δ, hΔi, e₀.trans (hlink i ρ ⟨hρ0, ?_⟩ v T hT (fun p hp => (hav p hp).1) Δ₀ Δ
    (by rw [hΔ₀]; rfl) hΔi)⟩
  exact hρ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (hrle i)))

end BordismPresentation.StringNets
