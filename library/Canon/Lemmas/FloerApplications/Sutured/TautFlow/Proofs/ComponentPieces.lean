/-
The components of a taut balanced sutured manifold are balanced and give taut pieces.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Taut
import Canon.Lemmas.FloerApplications.Surface.ChiMinusFamily
import Canon.Lemmas.FloerApplications.Sutured.Components
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Pushed

/-!
# Components of a taut sutured manifold

A sutured manifold may be disconnected, while a piece has a connected side.  A half of the
boundary of a component pushed in is a sided height; such heights on all components make one of
the whole, whose doubled level represents the class of `R(γ)`.  So in a taut one the complexities
of the two halves of each component agree, its halves have one Euler characteristic, and no
competitor in the piece of a component has a greater one.

## Main results

* `FarFloer.Sutured.TautFlow.isBalanced_restrictPart`: components are balanced.
* `FarFloer.Sutured.TautFlow.isTaut_of_isPieceModel_restrictPart`: their pieces are taut.
-/

noncomputable section

open Set Filter Function Metric Topology TopologicalSpace Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

/-- A space homeomorphic to a subspace without sphere components has none. -/
theorem sphereFree_of_homeomorph {X N : Type} [TopologicalSpace X] [TopologicalSpace N] {R : Set X}
    {A : Set N} (φ : R ≃ₜ A) (hR : ∀ x ∈ R,
      IsEmpty (connectedComponentIn R x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    SphereFree A := by
  intro y hy
  refine ⟨fun ψ => (hR _ (φ.symm ⟨y, hy⟩).2).false ?_⟩
  have hc : φ '' connectedComponent (φ.symm ⟨y, hy⟩) = connectedComponent (⟨y, hy⟩ : A) := by
    refine (φ.continuous.image_connectedComponent_subset _).trans
      (by rw [φ.apply_symm_apply]) |>.antisymm fun z hz => ?_
    exact ⟨φ.symm z, φ.symm.continuous.image_connectedComponent_subset _ (mem_image_of_mem _ hz),
      φ.apply_symm_apply z⟩
  exact (Homeomorph.setCongr (connectedComponentIn_eq_image (φ.symm ⟨y, hy⟩).2)).trans
    ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans ((φ.image _).trans
      ((Homeomorph.setCongr hc).trans ((IsEmbedding.subtypeVal.homeomorphImage _).trans
        ((Homeomorph.setCongr (connectedComponentIn_eq_image hy).symm).trans ψ)))))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : Sutured.SuturedManifold o)

/-- A half of `R(γ)` has no sphere components if `R(γ)` has none. -/
theorem isEmpty_sphere_of_half {R R' : Set M} (hR : IsClosed R) (hR' : IsClosed R')
    (hd : Disjoint R R') (hRR : R ∪ R' = γ.surfaceR)
    (hS : ∀ x ∈ γ.surfaceR,
      ¬ Nonempty (connectedComponentIn γ.surfaceR x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {x : M} (hx : x ∈ R) :
    IsEmpty (connectedComponentIn R x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hxS : x ∈ γ.surfaceR := hRR ▸ Or.inl hx
  refine ⟨fun ψ => hS x hxS ⟨(Homeomorph.setCongr ?_).trans ψ⟩⟩
  refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxS) fun z hz => ?_) (isPreconnected_connectedComponentIn
      |>.subset_connectedComponentIn (mem_connectedComponentIn hx)
        ((connectedComponentIn_subset _ _).trans (hRR ▸ subset_union_left)))
  by_contra hzR
  obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := γ.surfaceR) (x := x)) R R' hR hR'
    ((connectedComponentIn_subset _ _).trans_eq hRR.symm) ⟨x, mem_connectedComponentIn hxS, hx⟩
    ⟨z, hz, ((connectedComponentIn_subset _ _).trans_eq hRR.symm hz).resolve_left hzR⟩
  exact disjoint_left.1 hd hw hw'

/-- In a connected sutured manifold without tori whose `R(γ)` is incompressible and without
spheres, each half pushed in is the zero level of a sided height, with at most as many discs as
either half. -/
theorem exists_pushedHalves [ConnectedSpace M] (hT : γ.tori = ∅)
    (hI : Manifold3.IsLoopIncompressible γ.surfaceR)
    (hS : ∀ x ∈ γ.surfaceR,
      ¬ Nonempty (connectedComponentIn γ.surfaceR x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {a b : ℕ} (ha : Surface.HasChiMinus γ.rPlus a) (hb : Surface.HasChiMinus γ.rMinus b) :
    (∃ G, Sutured.NotTaut.IsSidedHeight γ G ∧ Surface.HasChiMinus ↥(G ⁻¹' {0}) a) ∧
    (∃ G, Sutured.NotTaut.IsSidedHeight γ G ∧ Surface.HasChiMinus ↥(G ⁻¹' {0}) b) ∧
      AlgebraicTopology.eulerCharacteristic γ.rPlus + a ≤
        AlgebraicTopology.eulerCharacteristic γ.rMinus + b ∧
      AlgebraicTopology.eulerCharacteristic γ.rMinus + b ≤
        AlgebraicTopology.eulerCharacteristic γ.rPlus + a := by
  obtain ⟨N, _, _, _, _, _, _, -, P, e, hm, -, -⟩ := γ.exists_pieceModel hT
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  suffices H : ∀ (R R' : Set M) (t : ℝ), γ.IsSideOfPiece P e R t → γ.IsSideOfPiece P e R' (-t) →
      Disjoint R R' → R ∪ R' = γ.surfaceR → ∀ {c c' : ℕ}, Surface.HasChiMinus R c →
      Surface.HasChiMinus R' c' →
      (∃ G, Sutured.NotTaut.IsSidedHeight γ G ∧ Surface.HasChiMinus ↥(G ⁻¹' {0}) c) ∧
        AlgebraicTopology.eulerCharacteristic R + c ≤
          AlgebraicTopology.eulerCharacteristic R' + c' by
    have h₁ := H _ _ 1 (hm.isSideOfPiece_rPlus hT) (hm.isSideOfPiece_rMinus hT)
      γ.disjoint_rPlus_rMinus rfl ha hb
    have h₂ := H _ _ (-1) (hm.isSideOfPiece_rMinus hT)
      (by rw [neg_neg]; exact hm.isSideOfPiece_rPlus hT)
      γ.disjoint_rPlus_rMinus.symm (union_comm _ _) hb ha
    exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩
  intro R R' t hR hR' hd hRR c c' hc hc'
  obtain ⟨φ, -⟩ := hm.exists_partHomeomorph hR
  obtain ⟨g, hg, ⟨ψ⟩⟩ := P.exists_isCompetitor_part (a := -t) (by rw [abs_neg]; exact hR.abs_eq)
    (R := {n | P.height n = 0 ∧ 0 ≤ t * P.sign n}) (by ext n; simp [neg_mul])
    (sphereFree_of_homeomorph φ fun x hx =>
      isEmpty_sphere_of_half γ hR.isClosed hR'.isClosed hd hRR hS hx)
  obtain ⟨η, hns⟩ := hm.exists_levelHomeomorph_comp hg
  have hcS : Surface.HasChiMinus ↥((g ∘ e) ⁻¹' {0}) c :=
    hc.of_homeomorph (φ.trans (ψ.symm.trans η.symm))
  refine ⟨⟨g ∘ e, hm.isSidedHeight_comp hg, hcS⟩, ?_⟩
  obtain ⟨-, χS, hχS, -, hSeq⟩ := hcS.exists_hasEulerChar_discs
  obtain ⟨hfin, χ', hχ', hle, -⟩ := hc'.exists_hasEulerChar_discs
  have hdisc := hm.ncard_discComponents_le hT hI hR'
    (by rw [← hRR, union_sdiff_cancel_right (disjoint_iff_inter_eq_empty.1 hd).subset]
        exact hR.isClosed) hfin hg
  have hχR := hχS.of_homeomorph (η.trans (ψ.trans φ.symm))
  rw [AlgebraicTopology.eulerCharacteristic_eq_other, hχR.eulerCharacteristic_eq,
    AlgebraicTopology.eulerCharacteristic_eq_other, hχ'.eulerCharacteristic_eq, hSeq hns]
  omega

variable {γ}

/-- Two subsets seen in each other are homeomorphic: both are their intersection. -/
def preimageValHomeomorph {X : Type} [TopologicalSpace X] (S : Set X) (U : Set X) :
    ↥(Subtype.val ⁻¹' U : Set S) ≃ₜ ↥(Subtype.val ⁻¹' S : Set U) where
  toFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  invFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Sided heights on finitely many parts that make up the manifold make one. -/
theorem exists_sidedHeight_glue {ι : Type*} [Fintype ι] (V : ι → Opens M)
    [∀ c, CompactSpace (V c)] (hV : ∀ c, IsClosed (V c : Set M))
    (hd : Pairwise fun c d => Disjoint (V c : Set M) (V d))
    (hcov : ∀ x, ∃ c, x ∈ V c) (G : ∀ c, V c → ℝ)
    (hG : ∀ c, Sutured.NotTaut.IsSidedHeight (restrictPart γ (V c) (hV c)) (G c))
    {q : ι → ℕ} (hq : ∀ c, Surface.HasChiMinus ↥(G c ⁻¹' {0}) (q c)) :
    ∃ H, Sutured.NotTaut.IsSidedHeight γ H ∧ Surface.HasChiMinus ↥(H ⁻¹' {0}) (∑ c, q c) := by
  choose c hc using hcov
  let H : M → ℝ := fun x => G (c x) ⟨x, hc x⟩
  have hH : ∀ d, ∀ y : V d, H y = G d y := fun d y => by
    have hcd : c y = d := by
      by_contra h
      exact disjoint_left.1 (hd h) (hc y) y.2
    have key : ∀ d' (h : (y : M) ∈ V d'), d' = d → G d' ⟨y, h⟩ = G d y := by
      rintro _ _ rfl
      rfl
    exact key _ (hc y) hcd
  have hHd : ∀ d, H ∘ (Subtype.val : V d → M) = G d := fun d => funext (hH d)
  have hsm : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H := fun x => by
    refine (contMDiffAt_subtype_iff (U := V (c x)) (x := ⟨x, hc x⟩)).1 ?_
    exact ((hG (c x)).contMDiff.congr fun y => hH (c x) y) ⟨x, hc x⟩
  refine ⟨H, ⟨⟨hsm, fun x hx => ?_⟩, fun x hx => (hG (c x)).neg_of_mem ⟨x, hc x⟩ hx,
    fun x hx => (hG (c x)).pos_of_mem ⟨x, hc x⟩ hx⟩, ?_⟩
  · obtain ⟨v, hv, hne⟩ := (hG (c x)).regular ⟨x, hc x⟩ hx
    refine ⟨v, hv, ?_⟩
    rw [← hHd, mfderiv_comp (⟨x, hc x⟩ : V (c x)) ((hsm x).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val] at hne
    exact hne
  · refine FarFloer.hasChiMinus_sum (fun d => Subtype.val ⁻¹' (V d : Set M))
      (fun d => (V d).2.preimage continuous_subtype_val) (fun d d' h => (hd h).preimage _)
      (eq_univ_of_forall fun x => mem_iUnion.2 ⟨c x.1, hc x.1⟩) fun d => ?_
    refine (hq d).of_homeomorph ((Homeomorph.setCongr ?_).trans (preimageValHomeomorph _ _).symm)
    ext y
    show G d y = 0 ↔ H y = 0
    rw [hH]

/-- The complexities of the halves of the parts of a taut sutured manifold add up to at most twice
that of the levels of sided heights on the parts. -/
theorem exists_complexities (ht : γ.IsTaut) {ι : Type*} [Fintype ι] (V : ι → Opens M)
    [∀ c, CompactSpace (V c)] (hV : ∀ c, IsClosed (V c : Set M))
    (hd : Pairwise fun c d => Disjoint (V c : Set M) (V d)) (hcov : ∀ x, ∃ c, x ∈ V c) :
    ∃ a b : ι → ℕ,
      (∀ c, Surface.HasChiMinus (restrictPart γ (V c) (hV c)).rPlus (a c)) ∧
      (∀ c, Surface.HasChiMinus (restrictPart γ (V c) (hV c)).rMinus (b c)) ∧
      ∀ (G : ∀ c, V c → ℝ) (q : ι → ℕ),
        (∀ c, Sutured.NotTaut.IsSidedHeight (restrictPart γ (V c) (hV c)) (G c)) →
        (∀ c, Surface.HasChiMinus ↥(G c ⁻¹' {0}) (q c)) → ∑ c, (a c + b c) ≤ 2 * ∑ c, q c := by
  obtain ⟨-, -, -, n, hn, hmin⟩ := ht
  let R : Bool → Set M := fun s => bif s then γ.rPlus else γ.rMinus
  have hRcl : ∀ s, IsClosed (R s) := fun s => by
    cases s
    exacts [γ.isClosed_rMinus, γ.isClosed_rPlus]
  have hRd : ∀ s s', s ≠ s' → Disjoint (R s) (R s') := fun s s' h => by
    cases s <;> cases s'
    exacts [absurd rfl h, γ.disjoint_rPlus_rMinus.symm, γ.disjoint_rPlus_rMinus, absurd rfl h]
  have hsub : ∀ s, R s ⊆ γ.surfaceR := fun s => by
    cases s
    exacts [subset_union_right, subset_union_left]
  let A : ι × Bool → Set γ.surfaceR := fun p => Subtype.val ⁻¹' (R p.2 ∩ V p.1)
  have hclR : ∀ s, IsClopen (Subtype.val ⁻¹' R s : Set γ.surfaceR) := fun s =>
    ⟨(hRcl s).preimage continuous_subtype_val, by
      rw [← isClosed_compl_iff, show (Subtype.val ⁻¹' R s : Set γ.surfaceR)ᶜ =
        Subtype.val ⁻¹' R (!s) from ?_]
      · exact (hRcl _).preimage continuous_subtype_val
      ext x
      cases s
      · exact ⟨fun h => x.2.resolve_right h, fun h => disjoint_left.1 γ.disjoint_rPlus_rMinus h⟩
      · exact ⟨fun h => x.2.resolve_left h, fun h => disjoint_right.1 γ.disjoint_rPlus_rMinus h⟩⟩
  obtain ⟨a, ha, hsum⟩ := FarFloer.exists_hasChiMinus_parts hn A
    (fun p => (hclR p.2).inter ⟨(hV p.1).preimage continuous_subtype_val,
      (V p.1).2.preimage continuous_subtype_val⟩)
    (fun p p' h => by
      by_cases h1 : p.1 = p'.1
      · exact (((hRd _ _ fun h2 => h (Prod.ext h1 h2)).mono inter_subset_left
          inter_subset_left).preimage _)
      · exact ((hd h1).mono inter_subset_right inter_subset_right).preimage _)
  let θ : ∀ c s, ↥(A (c, s)) ≃ₜ ↥(Subtype.val ⁻¹' R s : Set (V c)) := fun c s =>
    { toFun := fun x => ⟨⟨x.1.1, x.2.2⟩, x.2.1⟩
      invFun := fun x => ⟨⟨x.1.1, hsub s x.2⟩, x.2, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun c => a (c, true), fun c => a (c, false), fun c => (ha _).of_homeomorph (θ c true),
    fun c => (ha _).of_homeomorph (θ c false), fun G q hG hq => ?_⟩
  obtain ⟨H, hH, hHq⟩ := exists_sidedHeight_glue V hV hd hcov G hG hq
  obtain ⟨S, hSR, hSc⟩ := hH.exists_isHomologousToR hHq
  refine le_trans (le_of_eq ?_) (hsum.trans (hmin S _ hSR hSc))
  rw [Fintype.sum_prod_type]
  simp

variable {U : Opens M} [CompactSpace U] [ConnectedSpace U] (hU : IsClosed (U : Set M))

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace U] in
/-- An open and closed connected part, with the other components, makes up the manifold. -/
theorem exists_components (hU : IsClosed (U : Set M)) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → Opens M) (c₀ : ι), V c₀ = U ∧
      (∀ c, IsClosed (V c : Set M)) ∧ (∀ c, ConnectedSpace (V c)) ∧
      Pairwise (fun c d => Disjoint (V c : Set M) (V d)) ∧ ∀ x, ∃ c, x ∈ V c := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have : Finite (ConnectedComponents M) := inferInstance
  let V : ConnectedComponents M → Opens M := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  obtain ⟨x₀, hx₀⟩ := isConnected_iff_connectedSpace.2 ‹ConnectedSpace U› |>.nonempty
  refine ⟨_, Fintype.ofFinite _, V, ConnectedComponents.mk x₀, ?_, fun c =>
    (isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe, fun c => ?_,
    fun c d h => (disjoint_singleton.2 h).preimage _,
    fun x => ⟨ConnectedComponents.mk x, rfl⟩⟩
  · refine Opens.ext (Subset.antisymm ?_ fun y hy => ?_)
    · show ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x₀} ⊆ (U : Set M)
      rw [connectedComponents_preimage_singleton]
      exact IsClopen.connectedComponent_subset ⟨hU, U.2⟩ hx₀
    · exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_iff_preconnectedSpace.2
        inferInstance).subset_connectedComponent hx₀ hy)
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine isConnected_iff_connectedSpace.1 ?_
    show IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent

/-- The incompressibility of `R(γ)` passes to a part. -/
theorem isLoopIncompressible_restrictPart {U : Opens M} [CompactSpace U]
    (hU : IsClosed (U : Set M)) (hI : Manifold3.IsLoopIncompressible γ.surfaceR) :
    Manifold3.IsLoopIncompressible (restrictPart γ U hU).surfaceR := by
  intro d hd hpre
  obtain ⟨f, hf, hfC⟩ := hI (Subtype.val ∘ d) (IsEmbedding.subtypeVal.comp hd)
    (by rw [← hpre]; rfl)
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  let one : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hone : ‖(one : ℂ)‖ = 1 := by simp [one]
  obtain ⟨w, -, hw⟩ : ((f one : γ.surfaceR) : M) ∈
      (Subtype.val ∘ d) '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
    hfC.le (mem_image_of_mem f hone)
  have hmem : ∀ z, ((f z : γ.surfaceR) : M) ∈ U := fun z =>
    (isPreconnected_range (continuous_subtype_val.comp hf.continuous)).subset_isClopen ⟨hU, U.2⟩
      ⟨_, mem_range_self one, show ((f one : γ.surfaceR) : M) ∈ U by rw [← hw]; exact (d w).2⟩
      (mem_range_self z)
  let g : closedBall (0 : ℂ) 1 → (restrictPart γ U hU).surfaceR := fun z =>
    ⟨⟨(f z : γ.surfaceR), hmem z⟩, (f z).2⟩
  have hg : Continuous g := ((continuous_subtype_val.comp hf.continuous).subtype_mk _).subtype_mk _
  refine ⟨g, (hg.isClosedEmbedding fun z z' h => hf.injective (Subtype.ext ?_)).isEmbedding, ?_⟩
  · exact congrArg (fun x : (restrictPart γ U hU).surfaceR => ((x : U) : M)) h
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨z', hz', h⟩ := hfC.le (mem_image_of_mem f hz)
      exact ⟨z', hz', Subtype.ext h⟩
    · rintro ⟨z, hz, hzx⟩
      obtain ⟨z', hz', h⟩ := hfC.ge (show (⟨(x : U), x.2⟩ : γ.surfaceR) ∈
        Subtype.val ⁻¹' _ from ⟨z, hz, congrArg Subtype.val hzx⟩)
      exact ⟨z', hz', Subtype.ext (Subtype.ext (congrArg (fun q : γ.surfaceR => (q : M)) h))⟩

/-- A part of a sutured manifold without sphere components in `R(γ)` has none there. -/
theorem not_sphere_restrictPart {U : Opens M} [CompactSpace U] (hU : IsClosed (U : Set M))
    (hS : ∀ x ∈ γ.surfaceR,
      ¬ Nonempty (connectedComponentIn γ.surfaceR x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∀ x ∈ (restrictPart γ U hU).surfaceR,
      ¬ Nonempty (connectedComponentIn (restrictPart γ U hU).surfaceR x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro x hx ⟨ψ⟩
  refine hS x hx ⟨(Homeomorph.setCongr ?_).trans
    ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans ψ)⟩
  refine Subset.antisymm (fun y hy => ?_)
    ((isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn)
      |>.subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_)
  · have hsub : connectedComponentIn γ.surfaceR (x : M) ⊆ U :=
      isPreconnected_connectedComponentIn.subset_isClopen ⟨hU, U.2⟩
        ⟨_, mem_connectedComponentIn hx, x.2⟩
    have hpre : IsPreconnected
        (Subtype.val ⁻¹' connectedComponentIn γ.surfaceR (x : M) : Set U) := by
      rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
        image_preimage_eq_of_subset fun z hz => ⟨⟨z, hsub hz⟩, rfl⟩]
      exact isPreconnected_connectedComponentIn
    exact ⟨⟨y, hsub hy⟩, hpre.subset_connectedComponentIn
      (show (x : M) ∈ connectedComponentIn γ.surfaceR (x : M) from mem_connectedComponentIn hx)
      (preimage_mono (connectedComponentIn_subset _ _)) hy, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (connectedComponentIn_subset _ _ hy : y ∈ (restrictPart γ U hU).surfaceR)

/-- The parts of a taut balanced sutured manifold with tori none have equal halves, and sided
heights on one part have levels at least as complex. -/
theorem exists_part_complexities (ht : γ.IsTaut) (hb : γ.IsBalanced) :
    ∃ a, Surface.HasChiMinus (restrictPart γ U hU).rPlus a ∧
      Surface.HasChiMinus (restrictPart γ U hU).rMinus a ∧
      AlgebraicTopology.eulerCharacteristic (restrictPart γ U hU).rPlus =
        AlgebraicTopology.eulerCharacteristic (restrictPart γ U hU).rMinus ∧
      ∀ G q, Sutured.NotTaut.IsSidedHeight (restrictPart γ U hU) G →
        Surface.HasChiMinus ↥(G ⁻¹' {0}) q → a ≤ q := by
  classical
  obtain ⟨ι, _, V, c₀, rfl, hV, hVc, hd, hcov⟩ := exists_components hU
  have : ∀ c, CompactSpace (V c) := fun c => isCompact_iff_compactSpace.1 (hV c).isCompact
  obtain ⟨a, b, ha, hb', hle⟩ := exists_complexities ht V hV hd hcov
  have hT : ∀ c, (restrictPart γ (V c) (hV c)).tori = ∅ := fun c =>
    show Subtype.val ⁻¹' γ.tori = ∅ by rw [hb.tori_eq_empty, preimage_empty]
  have hpush : ∀ c, _ := fun c =>
    haveI := hVc c
    exists_pushedHalves (restrictPart γ (V c) (hV c)) (hT c)
      (isLoopIncompressible_restrictPart (hV c) ht.2.2.1)
      (not_sphere_restrictPart (hV c) ht.2.1) (ha c) (hb' c)
  have hsmall : ∀ c, ∃ G, Sutured.NotTaut.IsSidedHeight (restrictPart γ (V c) (hV c)) G ∧
      Surface.HasChiMinus ↥(G ⁻¹' {0}) (min (a c) (b c)) := fun c => by
    rcases le_total (a c) (b c) with h | h
    · rw [min_eq_left h]
      exact (hpush c).1
    · rw [min_eq_right h]
      exact (hpush c).2.1
  choose G₀ hG₀ hG₀q using hsmall
  have hab : ∀ c, a c = b c := fun c => by
    by_contra hne
    have h2 := hle G₀ _ hG₀ hG₀q
    rw [Finset.mul_sum] at h2
    exact absurd h2 (not_le.2 (Finset.sum_lt_sum (fun d _ => by omega)
      ⟨c, Finset.mem_univ c, by omega⟩))
  refine ⟨a c₀, ha c₀, hab c₀ ▸ hb' c₀, ?_, fun G q hG hq => ?_⟩
  · obtain ⟨-, -, h₁, h₂⟩ := hpush c₀
    rw [hab c₀] at h₁ h₂
    omega
  · have h2 := hle (Function.update G₀ c₀ G) (Function.update a c₀ q) (fun c => ?_) fun c => ?_
    · rw [Finset.sum_congr rfl fun c _ => show a c + b c = 2 * a c by rw [← hab c, two_mul],
        ← Finset.mul_sum, Finset.sum_update_of_mem (Finset.mem_univ c₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), Finset.sdiff_singleton_eq_erase] at h2
      omega
    · by_cases h : c = c₀
      · subst h
        rwa [Function.update_self]
      · rw [Function.update_of_ne h]
        exact hG₀ c
    · by_cases h : c = c₀
      · subst h
        rw [Function.update_self, Function.update_self]
        exact hq
      · rw [Function.update_of_ne h, Function.update_of_ne h]
        have := hG₀q c
        rwa [← hab c, min_self] at this

/-- **A component of a taut balanced sutured manifold is balanced.** -/
theorem isBalanced_restrictPart (ht : γ.IsTaut) (hb : γ.IsBalanced) :
    (restrictPart γ U hU).IsBalanced := by
  obtain ⟨a, -, -, hχ, -⟩ := exists_part_complexities hU ht hb
  refine ⟨fun x => ?_, hχ, fun x hx => ?_⟩
  · obtain ⟨y, hy, hyb⟩ := hb.1 x
    have hyU : y ∈ U :=
      IsClopen.connectedComponent_subset ⟨hU, U.2⟩ x.2 hy
    exact ⟨⟨y, hyU⟩, PreconnectedSpace.connectedComponent_eq_univ x ▸ mem_univ _, hyb⟩
  · obtain ⟨y, hy, hyA⟩ := hb.2.2 x hx
    have hsub : connectedComponentIn ((𝓡∂ 3).boundary M) (x : M) ⊆ U :=
      isPreconnected_connectedComponentIn.subset_isClopen ⟨hU, U.2⟩
        ⟨_, mem_connectedComponentIn hx, x.2⟩
    refine ⟨⟨y, hsub hy⟩, ?_, ?_⟩
    · have hpre : IsPreconnected
          (Subtype.val ⁻¹' connectedComponentIn ((𝓡∂ 3).boundary M) (x : M) : Set U) := by
        rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
          image_preimage_eq_of_subset fun z hz => ⟨⟨z, hsub hz⟩, rfl⟩]
        exact isPreconnected_connectedComponentIn
      exact hpre.subset_connectedComponentIn
        (show (x : M) ∈ connectedComponentIn _ (x : M) from mem_connectedComponentIn hx)
        (preimage_mono (connectedComponentIn_subset _ _)) hy
    · obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 hyA
      obtain ⟨k, rfl⟩ := exists_partIndex_eq γ hU (show γ.collar i p ∈ U from hpy ▸ hsub hy)
      exact mem_iUnion.2 ⟨k, p, hp, Subtype.ext hpy⟩

omit [ConnectedSpace U] in
include hU in
/-- The interior of a component of a taut sutured manifold is irreducible. -/
theorem isIrreducible_manifoldInterior_part (ht : γ.IsTaut) :
    Canon.IsIrreducible ↥(Canon.manifoldInterior 3 U) :=
  have hI : Manifold3.IsIrreducible U := isIrreducible_of_isClopen ht.1 ⟨hU, U.2⟩
  (hI.toOther (TopManifold.isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩)).isIrreducible_manifoldInterior

/-- **The piece of a component of a taut balanced sutured manifold is taut.** -/
theorem isTaut_of_isPieceModel_restrictPart (ht : γ.IsTaut) (hb : γ.IsBalanced) {N : Type}
    [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (oN : Manifold.Orientation (𝓡 3) N) {P : Piece N} {e : U → N}
    (hm : (restrictPart γ U hU).IsPieceModel P e) : P.IsTaut := by
  have hbU : (restrictPart γ U hU).IsBalanced := isBalanced_restrictPart hU ht hb
  have hT : (restrictPart γ U hU).tori = ∅ := hbU.tori_eq_empty
  obtain ⟨a, ha, -, hχ, hmin⟩ := exists_part_complexities hU ht hb
  have hirr := isIrreducible_manifoldInterior_part hU ht
  obtain ⟨hp, hn⟩ := hm.eulerCharacteristic_parts hT
  refine ⟨Canon.Chartwise.spheresBoundBalls_of_isIrreducible oN.toOther
    ⟨{n | 0 < P.height n}, isOpen_lt continuous_const P.isCompactSide.contMDiff.continuous⟩
    (hirr.of_homeomorph ((hm.isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr hm.image_manifoldInterior))),
    by rw [hp, hn, hχ], fun g hg => ?_⟩
  have hsided := hm.isSidedHeight_comp hg
  obtain ⟨q, hq⟩ := hsided.toIsRegularHeight.exists_hasChiMinus (o.restrictOpens U)
  have hle := hmin _ q hsided hq
  obtain ⟨hfin, χP, hχP, hPle, -⟩ := ha.exists_hasEulerChar_discs
  obtain ⟨-, χS, hχS, -, hSeq⟩ := hq.exists_hasEulerChar_discs
  obtain ⟨η, hns⟩ := hm.exists_levelHomeomorph_comp hg
  have hdisc := hm.ncard_discComponents_le hT (isLoopIncompressible_restrictPart hU ht.2.2.1)
    (hm.isSideOfPiece_rPlus hT)
    (by rw [show (restrictPart γ U hU).surfaceR \ (restrictPart γ U hU).rPlus =
        (restrictPart γ U hU).rMinus from
      union_sdiff_cancel_left
        (disjoint_iff_inter_eq_empty.1 (restrictPart γ U hU).disjoint_rPlus_rMinus).subset]
        exact (restrictPart γ U hU).isClosed_rMinus) hfin hg
  rw [(hχS.of_homeomorph η).eulerCharacteristic_eq, hp,
    AlgebraicTopology.eulerCharacteristic_eq_other, hχP.eulerCharacteristic_eq, hSeq hns]
  omega

end FarFloer.Sutured.TautFlow

end
