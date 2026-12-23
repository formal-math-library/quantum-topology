/-
Moving the base point of a tube tree.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Defs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.TubeTree
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.GroupTheory.TreeAction.OneRelator

/-!
# The base point of a tube tree

The surface of a split has a point away from the torus, and what is said of the groups of the
surface, of the tubed surfaces and of the first piece with some circles killed moves along paths of
the surface.

## Main results

* `CyclicSurgery.Split.exists_two_le_collar`: a point away from the torus.
* `CyclicSurgery.Split.comap_circleKernel_le_of_path`: injectivity with circles killed.
* `CyclicSurgery.Split.exists_tubeTree_of_path`: a tree of a tube at another base point.
* `CyclicSurgery.Split.exists_tubeTree`: the tree of a tube at each base point.
-/

open Set Function MulAction Topology FundamentalGroup
open TreeSpelling (IsLocallyIndicable)
open TreeAction (IsFreeOnEdges)
open scoped NNReal
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M)

/-- A point of the surface at distance two from the torus. -/
theorem exists_two_le_collar :
    ∃ x : S.surface, ∀ q, S.collar q = (x : M) → 2 ≤ q.2 := by
  have h : (((1 : Circle) : ℂ) ^ S.num).im = 0 := by simp
  refine ⟨⟨S.collar ((1, 1), 2), (S.collar_mem_pieceOne _).2 h.le,
      (S.collar_mem_pieceTwo _).2 h.ge⟩,
    fun q hq => ?_⟩
  rw [S.isOpenEmbedding_collar.injective hq]

/-- The circle kernel moves along a path. -/
theorem map_circleKernel_of_path {A : Set M} {x y : A} (p : Path x y) (L : Set ℕ) :
    (S.circleKernel x L).map (fundamentalGroupMulEquivOfPath p : _ →* _) = S.circleKernel y L := by
  have key : ∀ {x y : A} (p : Path x y), ∀ g ∈ S.circleKernel x L,
      fundamentalGroupMulEquivOfPath p g ∈ S.circleKernel y L := by
    intro x y p
    suffices S.circleKernel x L ≤
        (S.circleKernel y L).comap (fundamentalGroupMulEquivOfPath p).toMonoidHom from
      fun g hg => this hg
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨l, hl, f, hf, u, c, k, rfl⟩
    refine Subgroup.subset_normalClosure ⟨l, hl, f, hf, u, p.symm.trans c, k, ?_⟩
    show fundamentalGroupMulEquivOfPath p _ = _
    rw [fundamentalGroupMulEquivOfPath_apply]
    refine congrArg fromPath ?_
    simp only [Path.Homotopic.Quotient.mk_trans, Path.trans_symm, Path.symm_symm,
      Path.Homotopic.Quotient.trans_assoc]
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun g hg => key p g hg) fun g hg => ?_
  exact ⟨fundamentalGroupMulEquivOfPath p.symm g, key p.symm g hg, by
    show fundamentalGroupMulEquivOfPath p _ = g
    simpa using fundamentalGroupMulEquivOfPath_symm_apply p.symm g⟩

/-- Injectivity with circles killed moves along paths. -/
theorem comap_circleKernel_le_of_path {A B : Set M} (hAB : A ⊆ B) {x y : A} (p : Path x y)
    (L : Set ℕ)
    (h : (S.circleKernel (Set.inclusion hAB x) L).comap
      (FundamentalGroup.map ⟨Set.inclusion hAB, continuous_inclusion hAB⟩ x) ≤
        S.circleKernel x L) :
    (S.circleKernel (Set.inclusion hAB y) L).comap
      (FundamentalGroup.map ⟨Set.inclusion hAB, continuous_inclusion hAB⟩ y) ≤
        S.circleKernel y L := by
  intro d hd
  obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective d
  rw [← S.map_circleKernel_of_path p]
  refine Subgroup.mem_map_of_mem _ (h ?_)
  rw [Subgroup.mem_comap, map_fundamentalGroupMulEquivOfPath,
    ← S.map_circleKernel_of_path (p.map (continuous_inclusion hAB))] at hd
  obtain ⟨k, hk, e⟩ := hd
  rwa [(fundamentalGroupMulEquivOfPath (p.map (continuous_inclusion hAB))).injective e] at hk

variable {x y : S.surface} (p : Path x y) {L L' : Finset ℕ} {i : ℕ}

include p in
/-- **A tube tree at another base point.** -/
theorem exists_tubeTree_of_path {V : Type}
    [act : MulAction (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x) ⧸
      S.circleKernel (Set.inclusion inter_subset_left x) (filledCircles L)) V]
    {T : SimpleGraph V} {W : Set V} {u v : V}
    (F : FundamentalGroup (S.tubedAt (2 * i + 1)) (S.intoTubed (2 * i + 1) x) →*
      FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x) (filledCircles L))
    (hF : F = (QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x)
        (filledCircles L))).comp (S.tubedHomOne x i))
    (hT : IsFreeOnEdges (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x) (filledCircles L)) T)
    (hWc : (T.induce W).Preconnected) (hGW : ∀ γ ∈ F.range, ∀ z ∈ W, γ • z ∈ W)
    (huv : T.Adj u v) (hu : u ∈ W) (hv : v ∈ W)
    (hone : ∀ ⦃a b⦄, T.Adj a b →
      ∃ γ : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x) (filledCircles L),
        s(γ • u, γ • v) = s(a, b))
    (hW : ∀ ⦃a b⦄, T.Adj a b → a ∈ W → b ∈ W →
      ∀ γ : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x) (filledCircles L),
        γ • a ∈ W → γ • b ∈ W → γ ∈ F.range)
    (hloc : ∀ z ∈ W, IsLocallyIndicable (stabilizer F.range z))
    (hmov : ∀ y', RepresentsLoop y' (S.surfaceCircle (2 * i + 1)) → ∀ z ∈ W,
      F (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x y') • z ≠ z)
    (hroot : ¬ Surface.IsOfType S.surface 0 (2 * S.num) 0 →
      ∀ y', RepresentsLoop y' (S.surfaceCircle (2 * i + 1)) → ∀ r ∈ F.range, ∀ k : ℕ,
      QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x) (filledCircles L))
        (S.surfaceHomOne x y') = r ^ k → k ≤ 1)
    (hstep : (S.circleKernel (Set.inclusion inter_subset_left x) (filledCircles L')).comap
        (S.surfaceHomOne x) ≤ S.circleKernel x (filledCircles L'))
    {J : Set ℕ} (hfix : ∀ k ∈ J, ∀ y', RepresentsLoop y' (S.surfaceCircle k) → ∃ z ∈ W,
      F (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x y') • z = z) :
    ∃ (V : Type) (_ : MulAction (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left y) ⧸
        S.circleKernel (Set.inclusion inter_subset_left y) (filledCircles L)) V)
      (T : SimpleGraph V) (W : Set V) (u v : V),
      let F := (QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left y)
        (filledCircles L))).comp (S.tubedHomOne y i)
      IsFreeOnEdges (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left y) ⧸
        S.circleKernel (Set.inclusion inter_subset_left y) (filledCircles L)) T ∧
      (T.induce W).Preconnected ∧ (∀ γ ∈ F.range, ∀ z ∈ W, γ • z ∈ W) ∧
      T.Adj u v ∧ u ∈ W ∧ v ∈ W ∧
      (∀ ⦃a b⦄, T.Adj a b →
        ∃ γ : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left y) ⧸
        S.circleKernel (Set.inclusion inter_subset_left y) (filledCircles L),
        s(γ • u, γ • v) = s(a, b)) ∧
      (∀ ⦃a b⦄, T.Adj a b → a ∈ W → b ∈ W →
        ∀ γ : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left y) ⧸
          S.circleKernel (Set.inclusion inter_subset_left y) (filledCircles L),
          γ • a ∈ W → γ • b ∈ W → γ ∈ F.range) ∧
      (∀ z ∈ W, IsLocallyIndicable (stabilizer F.range z)) ∧
      (∀ y', RepresentsLoop y' (S.surfaceCircle (2 * i + 1)) → ∀ z ∈ W,
        F (FundamentalGroup.map (S.intoTubed (2 * i + 1)) y y') • z ≠ z) ∧
      (¬ Surface.IsOfType S.surface 0 (2 * S.num) 0 →
        ∀ y', RepresentsLoop y' (S.surfaceCircle (2 * i + 1)) → ∀ r ∈ F.range, ∀ k : ℕ,
        QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left y) (filledCircles L))
          (S.surfaceHomOne y y') = r ^ k → k ≤ 1) ∧
      (S.circleKernel (Set.inclusion inter_subset_left y) (filledCircles L')).comap
        (S.surfaceHomOne y) ≤ S.circleKernel y (filledCircles L') ∧
      ∀ k ∈ J, ∀ y', RepresentsLoop y' (S.surfaceCircle k) → ∃ z ∈ W,
        F (FundamentalGroup.map (S.intoTubed (2 * i + 1)) y y') • z = z := by
  subst hF
  let iA : C(S.surface, S.pieceOne) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let iT : C(S.tubedAt (2 * i + 1), S.pieceOne) :=
    ⟨Set.inclusion (S.tubedAt_subset_pieceOne i), continuous_inclusion _⟩
  let pA : Path (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x)
      (Set.inclusion inter_subset_left y) := p.map iA.continuous
  let pT := p.map (S.intoTubed (2 * i + 1)).continuous
  let φ := (QuotientGroup.congr _ _ (fundamentalGroupMulEquivOfPath pA)
    (S.map_circleKernel_of_path pA (filledCircles L))).symm
  have hφ : ∀ g, φ (QuotientGroup.mk (fundamentalGroupMulEquivOfPath pA g)) = QuotientGroup.mk g :=
    fun g => φ.symm.injective ((φ.symm_apply_apply _).trans rfl)
  have hT' : ∀ g, S.tubedHomOne y i (fundamentalGroupMulEquivOfPath pT g) =
      fundamentalGroupMulEquivOfPath pA (S.tubedHomOne x i g) := fun g =>
    map_fundamentalGroupMulEquivOfPath iT pT g
  have hA : ∀ g, S.surfaceHomOne y (fundamentalGroupMulEquivOfPath p g) =
      fundamentalGroupMulEquivOfPath pA (S.surfaceHomOne x g) :=
    map_fundamentalGroupMulEquivOfPath iA p
  set F := (QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x)
    (filledCircles L))).comp (S.tubedHomOne x i) with hFdef
  set F' := (QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left y)
    (filledCircles L))).comp (S.tubedHomOne y i) with hF'def
  have hFF : ∀ g, φ (F' (fundamentalGroupMulEquivOfPath pT g)) = F g := fun g =>
    (congrArg (fun h => φ (QuotientGroup.mk h)) (hT' g)).trans (hφ _)
  have hrange : ∀ γ, γ ∈ F'.range ↔ φ γ ∈ F.range := fun γ => by
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath pT).surjective g
      exact ⟨g, (hFF g).symm⟩
    · rintro ⟨g, hg⟩
      exact ⟨fundamentalGroupMulEquivOfPath pT g, φ.injective ((hFF g).trans hg)⟩
  let : MulAction _ V := MulAction.compHom V φ.toMonoidHom
  have hFy : ∀ g, φ (F' (FundamentalGroup.map (S.intoTubed (2 * i + 1)) y
      (fundamentalGroupMulEquivOfPath p g))) =
        F (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x g) := fun g => by
    rw [map_fundamentalGroupMulEquivOfPath]
    exact hFF _
  refine ⟨V, inferInstance, T, W, u, v,
    ⟨hT.isTree, fun g a b h => hT.adj (φ g) h,
      fun g a b h hg => φ.injective ((hT.eq_one h hg).trans (map_one φ).symm)⟩,
    hWc, fun γ hγ z hz => hGW (φ γ) ((hrange γ).1 hγ) z hz, huv, hu, hv, fun a b h => ?_,
    fun a b h ha hb γ hγa hγb => (hrange γ).2 (hW h ha hb (φ γ) hγa hγb), fun z hz => ?_,
    fun y' hy' z hz => ?_, fun hg y' hy' r hr k hk => ?_,
    S.comap_circleKernel_le_of_path inter_subset_left p _ hstep, fun k hk y' hy' => ?_⟩
  · obtain ⟨γ, hγ⟩ := hone h
    refine ⟨φ.symm γ, ?_⟩
    show s(φ (φ.symm γ) • u, φ (φ.symm γ) • v) = _
    rwa [φ.apply_symm_apply]
  · refine (hloc z hz).of_injective
      { toFun := fun g => ⟨⟨φ g.1.1, (hrange _).1 g.1.2⟩, g.2⟩
        map_one' := Subtype.ext (Subtype.ext (map_one φ))
        map_mul' := fun g h => Subtype.ext (Subtype.ext (map_mul φ g.1.1 h.1.1)) }
      fun g h e => Subtype.ext (Subtype.ext (φ.injective
        (congrArg Subtype.val (congrArg Subtype.val e))))
  · obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective y'
    show φ (F' _) • z ≠ z
    rw [hFy]
    exact hmov g ((representsLoop_mulEquivOfPath_iff p).1 hy') z hz
  · obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective y'
    refine hroot hg g ((representsLoop_mulEquivOfPath_iff p).1 hy') (φ r) ((hrange r).1 hr) k ?_
    rw [← map_pow, ← hk]
    exact ((congrArg (fun h => φ (QuotientGroup.mk h)) (hA g)).trans (hφ _)).symm
  · obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective y'
    obtain ⟨z, hz, h⟩ := hfix k hk g ((representsLoop_mulEquivOfPath_iff p).1 hy')
    refine ⟨z, hz, ?_⟩
    show φ (F' _) • z = z
    rwa [hFy]

/-- **The tree of a tube at each base point.** -/
theorem exists_tubeTree [T2Space M] [CompactSpace M] [PathConnectedSpace S.surface]
    (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
    (x₀ : S.surface) (h₁ : IsPathConnected S.pieceOne)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hL : L ⊆ Finset.range S.num)
    (hi : i < S.num) (hiL : i ∉ L)
    (hF : (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
        (S.surfaceHomOne x₀) ≤ S.circleKernel x₀ (filledCircles L))
    (hn : ¬ (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
        (S.tubedHomOne x₀ i) ≤ S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles L)) :
    ∃ (V : Type) (_ : MulAction (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)) V)
      (T : SimpleGraph V) (W : Set V) (u v : V),
      let F := (QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles L))).comp (S.tubedHomOne x₀ i)
      IsFreeOnEdges (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)) T ∧
      (T.induce W).Preconnected ∧ (∀ γ ∈ F.range, ∀ z ∈ W, γ • z ∈ W) ∧
      T.Adj u v ∧ u ∈ W ∧ v ∈ W ∧
      (∀ ⦃x y⦄, T.Adj x y → ∃ γ : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L),
        s(γ • u, γ • v) = s(x, y)) ∧
      (∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W →
        ∀ γ : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
          S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L),
          γ • x ∈ W → γ • y ∈ W → γ ∈ F.range) ∧
      (∀ z ∈ W, IsLocallyIndicable (stabilizer F.range z)) ∧
      (∀ y, RepresentsLoop y (S.surfaceCircle (2 * i + 1)) → ∀ z ∈ W,
        F (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀ y) • z ≠ z) ∧
      (¬ Surface.IsOfType S.surface 0 (2 * S.num) 0 →
        ∀ y, RepresentsLoop y (S.surfaceCircle (2 * i + 1)) → ∀ r ∈ F.range, ∀ k : ℕ,
        QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L))
          (S.surfaceHomOne x₀ y) = r ^ k → k ≤ 1) ∧
      (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles (insert i L))).comap
        (S.surfaceHomOne x₀) ≤ S.circleKernel x₀ (filledCircles (insert i L)) ∧
      ∀ k ∈ filledCircles (Finset.range S.num \ insert i L),
        ∀ y, RepresentsLoop y (S.surfaceCircle k) → ∃ z ∈ W,
          F (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀ y) • z = z := by
  obtain ⟨x₁, hx₁⟩ := S.exists_two_le_collar
  let p : Path x₀ x₁ := PathConnectedSpace.somePath x₀ x₁
  obtain ⟨V, _, T, W, u, v, hT, hWc, hGW, huv, hu, hv, hone, hW, hloc, hmov, hroot, hstep,
      hfix⟩ :=
    S.exists_tubeTree_of_far hor hbd x₁ h₁ hflat hx₁ hL hi hiL
      (S.comap_circleKernel_le_of_path inter_subset_left p _ hF)
      fun h => hn (S.comap_circleKernel_le_of_path (S.tubedAt_subset_pieceOne i)
        (p.symm.map (S.intoTubed (2 * i + 1)).continuous) _ h)
  exact S.exists_tubeTree_of_path p.symm _ rfl hT hWc hGW huv hu hv hone hW hloc hmov
    hroot hstep hfix

end CyclicSurgery.Split

end
