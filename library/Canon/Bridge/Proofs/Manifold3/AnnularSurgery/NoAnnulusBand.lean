/-
A least surface has no accidental annulus: the case of a band in the part.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.FixedPiece
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.PieceRegion
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.RaisedBand
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.SideRegion
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Slide

/-!
# No accidental annulus at a band

Let a surface be least in a surgery-closed family relative to an open part `O` of the boundary.
No deck transformation `g` keeps a lift of it and is, along a lifted component of `O` beside and
off that lift, a power of the core of a band.

Route: in the piece of the cut side between the two, the loop of `g` in the parallel of the surface
is homotopic to a power of the raised core, so the annulus lemma gives an annulus between them; a
least surface at the end of a lift of the annulus meets a lifted component of `O` kept with it,
and by malnormality this is a translate of the given one by an element that fixes it.

## Main results

* `Canon.CutFrame.false_of_band`
-/

noncomputable section

open Set Function Topology unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open AnnulusLemma (bandArc)
open scoped Manifold ContDiff Pointwise Real

namespace Canon

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}

/-- A relation between a rim and a loop along a path, read in the deck transformations: the
translation of a lifted line over the rim is, to the powers, a conjugate of the transformation of
the loop, by an element that carries the end of the lifted path to the line. -/
theorem IsUniversalCover.exists_conj_of_lifted_rim [LocallyPathConnectedSpace W]
    (hp : IsUniversalCover p) {Y : Type} [TopologicalSpace Y] (ι : C(Y, M)) {rim : C(Circle, Y)}
    (Λ : C(ℝ, W)) (hΛ : ∀ θ, p (Λ θ) = ι (rim (Circle.exp θ))) {δ : deckTransformations p}
    (hδ : δ • Λ 0 = Λ (2 * π)) {y : Y} {w : W} (hy : ι y = p w) (ν : Path y (rim 1))
    {l : FundamentalGroup Y y} {i j : ℤ}
    (hij : FundamentalGroup.fromPath (((qmk ν).trans (Canon.curveClass rim).toPath).trans
      (qmk ν).symm) ^ i = l ^ j) :
    ∃ (f : W) (Γ : Path w f) (t : deckTransformations p), (∀ s, p (Γ s) = ι (ν s)) ∧
      t • f = Λ 0 ∧ δ⁻¹ ^ i = t * hp.loopDeck ι hy l ^ j * t⁻¹ := by
  have := hp.simplyConnectedSpace
  obtain ⟨f, Γ, hf, hΓ⟩ := hp.exists_lifted_path ι ν hy
  have h1 : p (Λ 0) = ι (rim 1) := by rw [hΛ, Circle.exp_zero]
  obtain ⟨t, ht⟩ := exists_deckTransformation_apply_eq hp.isCoveringMap (h1.trans hf.symm)
  refine ⟨f, Γ, t, hΓ, ht, ?_⟩
  have hrim : hp.loopDeck ι h1.symm (curveClass rim) = δ⁻¹ := by
    let Γl : Path (Λ 0) (δ • Λ 0) :=
      ⟨⟨fun s => Λ (2 * π * (s : ℝ)), by fun_prop⟩, by simp, by simp [hδ]⟩
    refine hp.loopDeck_of_lift ι h1.symm (circlePath.map rim.continuous) Γl fun s => ?_
    show p (Λ (2 * π * (s : ℝ))) = ι (rim (Circle.exp (2 * π * (s : ℝ))))
    rw [hΛ]
  set δr := hp.loopDeck ι hf.symm (curveClass rim)
  have hpow : δr ^ i = hp.loopDeck ι hy l ^ j := by
    have h := congrArg (hp.loopDeck ι hy) hij
    rwa [map_zpow, map_zpow, hp.loopDeck_conj ι hy hf.symm ν Γ hΓ] at h
  have key : ∀ (v : W) (hv : ι (rim 1) = p v), t • f = v →
      hp.loopDeck ι hv (curveClass rim) = t * δr * t⁻¹ := by
    rintro v hv rfl
    exact hp.loopDeck_smul ι hf.symm t hv (curveClass rim)
  rw [hrim.symm.trans (key _ h1.symm ht), conj_zpow, hpow]

namespace CutFrame

open NormalSurfaces.Haken.Hierarchy

variable [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M} (D : CutFrame S)

/-- **The side of the surface towards a point off the slab**: on one side, what lies over the
level one within the slab from the point over the surface is joined to the point in the core. -/
theorem exists_side_level [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    [LocallyPathConnectedSpace W] (hS : IsClosed S) (hp : IsUniversalCover p) {x z : W}
    (hx : p x ∉ range D.slab) (hz : p z ∈ S)
    (hzx : z ∈ closure (connectedComponentIn (p ⁻¹' Sᶜ) x)) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ w, p w ∈ D.slab '' {q | (q.2 : ℝ) = e} →
      JoinedIn (p ⁻¹' range D.slab) z w → JoinedIn (p ⁻¹' D.cutCore) w x := by
  obtain ⟨e, he, y, α, β, hα, hβ⟩ := D.exists_side_path hS hp hx hz hzx
  refine ⟨e, he, fun w hw hzw => ?_⟩
  have he3 : e ∈ Ioo (-3 : ℝ) 3 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨P, hP⟩ := D.exists_lift_level hp ⟨e, he3⟩
  have hwy : JoinedIn (p ⁻¹' range D.slab) w y :=
    hzw.symm.trans ⟨α, fun s => image_subset_range _ _ (hα s)⟩
  have h := joinedIn_map_subtype P (B := p ⁻¹' D.cutCore) (fun v => by
    obtain ⟨q, -, hPv, -⟩ := hP v
    show p (P v) ∈ D.cutCore
    rw [hPv]
    rintro ⟨q', hq', he'⟩
    rw [D.isOpenEmbedding.injective he'] at hq'
    change |e| < 1 at hq'
    rcases he with rfl | rfl <;> norm_num at hq') hwy
  have hwfix : P ⟨w, hwy.source_mem⟩ = w := by
    obtain ⟨q, hq, -, hfix⟩ := hP ⟨w, hwy.source_mem⟩
    obtain ⟨q', hq', hwq'⟩ := hw
    obtain rfl := D.isOpenEmbedding.injective (hq.trans hwq'.symm)
    exact hfix (Subtype.ext hq')
  have hyfix : P ⟨y, hwy.target_mem⟩ = y := by
    obtain ⟨q, hq, -, hfix⟩ := hP ⟨y, hwy.target_mem⟩
    obtain ⟨q', ⟨h0, h1⟩, hq'⟩ := (show p y ∈ D.slab '' _ from α.target ▸ hα 1)
    obtain rfl := D.isOpenEmbedding.injective (hq.trans hq'.symm)
    have h2 : 1 ≤ |(q.2 : ℝ)| := le_of_not_gt fun h2 =>
      (show D.slab q ∈ D.cutCore by rw [hq]; exact (congrArg p β.source) ▸ hβ 0) ⟨q, h2, rfl⟩
    refine hfix (Subtype.ext ?_)
    show (q.2 : ℝ) = e
    rcases he with rfl | rfl <;> rcases le_abs.1 h2 with h2 | h2 <;> linarith
  rw [hwfix, hyfix] at h
  exact h.trans ⟨β, hβ⟩

/-- **A lift of an annulus standing on the raised part**: its translation keeps the component over
`O` of a point under its near end. -/
theorem exists_lifted_strip [LocallyPathConnectedSpace W] (hp : IsUniversalCover p)
    {c : Ico (0 : ℝ) 1} {r : C(W, W)}
    (hrδ : ∀ (δ : deckTransformations p) w, r (δ • w) = δ • r w)
    (hrp : ∀ w (hw : p w ∈ manifoldBoundary 3 M), p (r w) = D.collar (⟨p w, hw⟩, c))
    {O : Set M} (E : C(Circle × I, M))
    (hfoot : ∀ v, ∃ q : manifoldBoundary 3 M, (q : M) ∈ O ∧ E (v, 0) = D.collar (q, c))
    {a : W} (ha : p a = D.proj (E (1, 0))) :
    ∃ (F : C(I × ℝ, W)) (δ : deckTransformations p),
      (∀ v, p (F v) = E (Circle.exp v.2, v.1)) ∧ (∀ v, δ • F v = F (v.1, v.2 + 2 * π)) ∧
      δ • connectedComponentIn (p ⁻¹' O) a = connectedComponentIn (p ⁻¹' O) a := by
  have hcp := hp.isCoveringMap
  have := hp.simplyConnectedSpace
  have hproj : ∀ v, ∃ q : manifoldBoundary 3 M, D.proj (E (v, 0)) = q ∧ (q : M) ∈ O ∧
      E (v, 0) = D.collar (q, c) := fun v => by
    obtain ⟨q, hqO, hq⟩ := hfoot v
    exact ⟨q, by rw [hq, D.isCollar.proj_apply], hqO, hq⟩
  have hrE : ∀ w v, p w = D.proj (E (v, 0)) → p (r w) = E (v, 0) := fun w v hw => by
    obtain ⟨q, hq, -, hqE⟩ := hproj v
    refine (hrp w ((hw.trans hq) ▸ q.2)).trans (Eq.trans ?_ hqE.symm)
    exact congrArg D.collar (Prod.ext (Subtype.ext (hw.trans hq)) rfl)
  let H : C(I × ℝ, M) := ⟨fun v => E (Circle.exp v.2, v.1), by fun_prop⟩
  have : ContractibleSpace (I × ℝ) := by
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    infer_instance
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := hcp.existsUnique_continuousMap_lifts H ((0 : I), (0 : ℝ)) (r a) (by
    show p (r a) = E (Circle.exp 0, 0)
    rw [Circle.exp_zero]
    exact hrE a 1 ha)
  have hF : ∀ v, p (F v) = E (Circle.exp v.2, v.1) := congrFun hFp
  obtain ⟨δ, hδ0⟩ := exists_deckTransformation_apply_eq hcp
    (show p (F (0, 2 * π)) = p (F (0, 0)) by rw [hF, hF]; simp)
  have hδ : ∀ v, δ • F v = F (v.1, v.2 + 2 * π) := congrFun (hcp.eq_of_comp_eq
    (δ.1.continuous.comp F.continuous)
    (F.continuous.comp (f := fun v : I × ℝ => (v.1, v.2 + 2 * π)) (by fun_prop))
    (funext fun v => by
      show p (δ • F v) = p (F _)
      rw [show p (δ • F v) = p (F v) from δ.2 _, hF, hF, Circle.periodic_exp])
    (0, 0) (hδ0.trans (by simp)))
  -- the line under its near end
  have hprojc : Continuous fun θ : ℝ => D.proj (E (Circle.exp θ, 0)) :=
    D.isCollar.smooth_proj.continuousOn.comp_continuous (by fun_prop) fun θ => by
      obtain ⟨q, -, -, hq⟩ := hproj (Circle.exp θ)
      exact ⟨_, hq.symm⟩
  obtain ⟨L, ⟨hL0, hLp⟩, -⟩ := hcp.existsUnique_continuousMap_lifts
    (⟨_, hprojc⟩ : C(ℝ, M)) 0 a (by
      show p a = D.proj (E (Circle.exp 0, 0))
      rw [Circle.exp_zero, ha])
  have hL : ∀ θ, p (L θ) = D.proj (E (Circle.exp θ, 0)) := congrFun hLp
  have hrL : (fun θ => r (L θ)) = fun θ => F (0, θ) := by
    refine hcp.eq_of_comp_eq (r.continuous.comp L.continuous) (by fun_prop) (funext fun θ => ?_)
      0 ?_
    · show p (r (L θ)) = p (F (0, θ))
      rw [hF, hrE _ _ (hL θ)]
    · show r (L 0) = F (0, 0)
      rw [hL0, hF0]
  refine ⟨F, δ, hF, hδ, ?_⟩
  obtain ⟨δ', hδ'⟩ := exists_deckTransformation_apply_eq hcp
    (show p (L (2 * π)) = p a by rw [hL, ← hL0, hL]; simp)
  have hδδ : δ' = δ := by
    have h1 : δ' • r a = δ • r a := by rw [← hrδ, hδ', congrFun hrL (2 * π), ← hδ0, hF0]
    refine inv_mul_eq_one.1 (TorusTheorem.eq_one_of_smul_eq hp (t := r a) ?_)
    rw [mul_smul, ← h1, inv_smul_smul]
  rw [← hδδ]
  refine smul_component_of_joinedIn ⟨((Path.segment (0 : ℝ) (2 * π)).map L.continuous).cast
    hL0.symm hδ', fun s => ?_⟩
  show p (L _) ∈ O
  rw [hL]
  obtain ⟨q, hq, hqO, -⟩ := hproj (Circle.exp ((Path.segment (0 : ℝ) (2 * π)) s))
  exact hq ▸ hqO

variable [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [PathConnectedSpace M]
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y]

/-- **No accidental annulus at a band.** The band `η₀` lies in `O` off the slab, at the point `u`
joined to `x` there; the elements that fix the lifted part of `O` off `S` at `x` are words in its
core and `b`; the element `g`, a power of the core, fixes a lift of `S` that borders the piece at
`x` and misses the component of `O`. The piece is `Y`. -/
theorem false_of_band (hor : IsOrientableManifold 3 M) {Q₀ : Set M → Prop}
    (hQ₀ : IsSurgeryClosed Q₀) (hSQ : Q₀ S) {O : Set M}
    (hOB : O ⊆ manifoldBoundary 3 M)
    (hO : IsOpen (Subtype.val ⁻¹' O : Set (manifoldBoundary 3 M)))
    (hthin : ∀ R ∈ rims S, R ⊆ O → ∀ (s : S) (t), (s : M) ∈ R → D.slab (s, t) ∈ O)
    (hmin : ∀ U : Set M, Q₀ U → cuspComplexity O S ≤ cuspComplexity O U)
    [LocallyPathConnectedSpace W] (hp : IsUniversalCover p)
    (honce : ∀ u v, IsPreconnected (connectedComponentIn (p ⁻¹' S) u ∩
      connectedComponentIn (p ⁻¹' O) v))
    (hmal : ∀ g : deckTransformations p, g ≠ 1 → ∀ u v, p u ∈ O → p v ∈ O →
      g • connectedComponentIn (p ⁻¹' O) u = connectedComponentIn (p ⁻¹' O) u →
      g • connectedComponentIn (p ⁻¹' O) v = connectedComponentIn (p ⁻¹' O) v →
      connectedComponentIn (p ⁻¹' O) u = connectedComponentIn (p ⁻¹' O) v)
    (htf : ∀ g : deckTransformations p, g ≠ 1 → ¬ IsOfFinOrder g)
    {x u z : W} (η₀ : C(Circle × ℝ, M)) (hη₀ : IsEmbedding η₀) (hη₀O : range η₀ ⊆ O \ S)
    (hη₀o : IsOpen (Subtype.val ⁻¹' range η₀ : Set (manifoldBoundary 3 M)))
    (hη₀D : Disjoint (range D.slab) (range η₀))
    (hxu : JoinedIn (p ⁻¹' ((O \ S) \ range D.slab)) x u) (hu : η₀ (1, 0) = p u)
    (b : FundamentalGroup M (η₀ (1, 0)))
    (hb : (∃ ξ : Path (η₀ (1, -1)) (η₀ (1, 1)),
      (∀ s, ξ s ∈ (O \ S) \ (range D.slab ∪ η₀ '' {q | q.2 = 0})) ∧
      b = FundamentalGroup.fromPath (((qmk (bandArc η₀ (-1))).trans (qmk ξ)).trans
        (qmk (bandArc η₀ 1)).symm)) ∨ b = 1)
    (hcomm : Commute (hp.loopDeck (ContinuousMap.id M) hu (AnnulusLemma.coreClass η₀))
      (hp.loopDeck (ContinuousMap.id M) hu b))
    (hgen : ∀ δ : deckTransformations p,
      δ • connectedComponentIn (p ⁻¹' (O \ S)) x = connectedComponentIn (p ⁻¹' (O \ S)) x →
      ∃ i j : ℤ, δ = hp.loopDeck (ContinuousMap.id M) hu (AnnulusLemma.coreClass η₀) ^ i *
        hp.loopDeck (ContinuousMap.id M) hu b ^ j)
    {g : deckTransformations p} {m : ℤ} (hg1 : g ≠ 1)
    (hgm : g = hp.loopDeck (ContinuousMap.id M) hu (AnnulusLemma.coreClass η₀) ^ m)
    (hz : p z ∈ S) (hzx : z ∈ closure (connectedComponentIn (p ⁻¹' Sᶜ) x))
    (hgz : g • connectedComponentIn (p ⁻¹' S) z = connectedComponentIn (p ⁻¹' S) z)
    (hdisj : Disjoint (connectedComponentIn (p ⁻¹' S) z) (connectedComponentIn (p ⁻¹' O) x))
    (hY : TorusTheorem.IsBoundedPiece Y) {ι : C(Y, M)} {ρ : M → Y}
    (hιs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ ι) (hρι : LeftInverse ρ ι)
    (hρ : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ρ (range ι)) {x₀ : M}
    (hrange : range ι = connectedComponentIn {q | 1 / 2 ≤ D.cutFunction q} x₀)
    (hopen : IsOpen (Subtype.val ⁻¹' range ι : Set {q // 1 / 2 ≤ D.cutFunction q}))
    (hbd : ∀ y, y ∈ manifoldBoundary 3 Y ↔ D.cutFunction (ι y) = 1 / 2)
    (hιinj : ∀ y, Injective (FundamentalGroup.map ι y))
    (hx₀ : ∀ q : manifoldBoundary 3 M × Ico (0 : ℝ) 1, (q.1 : M) = p u →
      (q.2 : ℝ) = 3 * D.depth / 4 → D.collar q ∈ range ι) : False := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : CompactSpace Y := hY.compactSpace
  have : ConnectedSpace Y := hY.connectedSpace
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := (𝓡∂ 3).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hS : IsCutSurface S := hQ₀.isCutSurface hSQ
  have hSl := hS.1.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  -- the transformations of the band
  set a₀ := hp.loopDeck (ContinuousMap.id M) hu (AnnulusLemma.coreClass η₀) with ha₀
  set b₀ := hp.loopDeck (ContinuousMap.id M) hu b with hb₀
  have ha₀1 : a₀ ≠ 1 := fun h => hg1 (by rw [hgm, h, one_zpow])
  have huO : p u ∈ O := hxu.target_mem.1.1
  have hxO : p x ∈ O := hxu.source_mem.1.1
  have hxS : p x ∉ S := hxu.source_mem.1.2
  set C := connectedComponentIn (p ⁻¹' O) x with hCdef
  set Q := connectedComponentIn (p ⁻¹' (O \ S)) x with hQdef
  have hCu : C = connectedComponentIn (p ⁻¹' O) u :=
    connectedComponentIn_eq_of_joinedIn (hxu.mono fun _ hq => hq.1.1)
  have hQu : Q = connectedComponentIn (p ⁻¹' (O \ S)) u :=
    connectedComponentIn_eq_of_joinedIn (hxu.mono fun _ hq => hq.1)
  have hloop : ∀ γ : Path (η₀ (1, 0)) (η₀ (1, 0)), (∀ s, γ s ∈ O \ S) →
      hp.loopDeck (ContinuousMap.id M) hu (FundamentalGroup.fromPath (qmk γ)) • Q = Q ∧
      hp.loopDeck (ContinuousMap.id M) hu (FundamentalGroup.fromPath (qmk γ)) • C = C :=
    fun γ hγ => by
      rw [hQu, hCu]
      exact ⟨hp.loopDeck_smul_component (ContinuousMap.id M) hu γ hγ,
        hp.loopDeck_smul_component (ContinuousMap.id M) hu γ fun s => (hγ s).1⟩
  have haC : a₀ • Q = Q ∧ a₀ • C = C :=
    hloop (circlePath.map (η₀.comp ((ContinuousMap.id Circle).prodMk
      (.const Circle 0))).continuous) fun s => hη₀O (mem_range_self _)
  have hbC : b₀ • Q = Q := by
    rcases hb with ⟨ξ, hξ, hbξ⟩ | hb1
    · rw [hb₀, hbξ, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_trans]
      refine (hloop _ fun s => ?_).1
      have hs := mem_range_self (f := ((bandArc η₀ (-1)).trans ξ).trans (bandArc η₀ 1).symm) s
      rw [Path.trans_range, Path.trans_range, Path.symm_range] at hs
      rcases hs with (⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩
      exacts [hv ▸ hη₀O (mem_range_self _), hv ▸ (hξ v).1, hv ▸ hη₀O (mem_range_self _)]
    · rw [hb₀, hb1, map_one, one_smul]
  have hfix : ∀ {v : deckTransformations p}, v • C = C → ∀ n : ℤ, v ^ n • C = C := fun {v} hv n =>
    MulAction.mem_stabilizer_iff.1
      (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 hv) n)
  -- raising
  set 𝒬 := {q : M | 1 / 2 ≤ D.cutFunction q}
  have hT := D.depth_pos
  let c : Ico (0 : ℝ) 1 := ⟨3 * D.depth / 4, by linarith, by linarith [D.depth_lt]⟩
  have hcT : (c : ℝ) ≤ D.depth := by show 3 * D.depth / 4 ≤ D.depth; linarith
  obtain ⟨r, hrδ, hrp, hrS, hrQ⟩ := D.exists_lift_raised hp (c := c) rfl
  have hρc : ContinuousOn ρ (range ι) := hρ.continuousOn
  have hιρ : ∀ q ∈ range ι, ι (ρ q) = q := by
    rintro _ ⟨y, rfl⟩
    rw [hρι]
  have hιQ : ∀ v, ι v ∈ 𝒬 := fun v =>
    connectedComponentIn_subset _ _ (hrange ▸ mem_range_self v)
  have hsub : ∀ B ⊆ 𝒬, IsPreconnected B → (B ∩ range ι).Nonempty → B ⊆ range ι :=
    fun B hBQ hB hne => by
      rw [hrange] at hne ⊢
      exact subset_connectedComponentIn_of_inter_nonempty hB hBQ hne
  have hη₀B : ∀ w, η₀ w ∈ manifoldBoundary 3 M := fun w => hOB (hη₀O (mem_range_self w)).1
  have hoff : ∀ w, η₀ w ∉ range D.slab := fun w h =>
    Set.disjoint_left.1 hη₀D h (mem_range_self w)
  have hmem : ∀ w, D.collar (⟨η₀ w, hη₀B w⟩, c) ∈ range ι := fun w => by
    refine hsub _ ?_ (isPreconnected_range (f := fun w => D.collar (⟨η₀ w, hη₀B w⟩, c))
      (D.isCollar.isOpenEmbedding.continuous.comp (by fun_prop)))
      ⟨_, ⟨(1, 0), rfl⟩, hx₀ _ hu rfl⟩ (mem_range_self w)
    rintro _ ⟨w, rfl⟩
    exact (D.cutFunction_collar_eq_half (hoff w) rfl).ge
  obtain ⟨η, hιη, hηe, hηB, hηo⟩ :=
    D.exists_raised_band hρι hρc hbd hη₀ hη₀B hη₀o hoff rfl hmem
  have huB : p u ∈ manifoldBoundary 3 M := hOB huO
  have hηu : ι (η (1, 0)) = p (r u) := by
    rw [hιη, hrp u huB]
    exact congrArg D.collar (Prod.ext (Subtype.ext hu) rfl)
  have hΦinj : Injective (hp.loopDeck ι hηu) := hp.loopDeck_injective ι hηu (hιinj _)
  have hΦa : hp.loopDeck ι hηu (AnnulusLemma.coreClass η) = a₀ :=
    D.loopDeck_raised hp hrδ hrp ι hu hηu
      (circlePath.map (η₀.comp ((ContinuousMap.id Circle).prodMk
        (.const Circle 0))).continuous)
      (circlePath.map (η.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0))).continuous)
      (fun s => hη₀B _) fun s => hιη _
  obtain ⟨bY, hbY, hΦb⟩ := D.exists_raised_across hp hρι hρc hrange hbd rfl hrδ hrp hη₀B hιη hu
    hηu (b := b) (hb.imp_left fun ⟨ξ, hξ, hbξ⟩ =>
      ⟨ξ, fun s => ⟨hOB (hξ s).1.1, (hξ s).2⟩, hbξ⟩)
  -- the side, the loop along the surface, and its copy in the edge
  obtain ⟨e, he, hside⟩ := D.exists_side_level hS.1.1 hp hxu.source_mem.2 hz hzx
  obtain ⟨l, hl, hlg⟩ := hp.exists_loop_of_smul_component hz hgz
  have hnt : Nontrivial (FundamentalGroup S ⟨p z, hz⟩) :=
    hp.nontrivial_fundamentalGroup_of_loopDeck_ne_one (s := ⟨p z, hz⟩) rfl l hl
      (fun h => hg1 (inv_eq_one.1 (hlg.symm.trans h)))
  obtain ⟨R, R₀, Rp, κ, cl, hRp, hRpo, hR₀o, hRc, hR₀R, hRRp, hRpinj,
    ⟨hce, hcRp, hcoo, hcinj, hcR, hcov, hRpc, hrim⟩, hslide⟩ :=
      D.exists_sideRegion hS.1 hS.2.2.1 hS.2.2.2.1 hS.2.1 hnt he
  obtain ⟨xR, l', θ, hl', hθ, hll'⟩ := hslide ⟨p z, hz⟩ l hl
  have hRpe : ∀ q ∈ Rp, D.cutFunction q = 1 / 2 ∧ q ∈ D.slab '' {v | (v.2 : ℝ) = e} ∧
      q ∉ D.collar '' {v | (v.2 : ℝ) ≤ D.depth} := fun q hq => by
    obtain ⟨⟨w, hw, rfl⟩, hK⟩ := hRp hq
    refine ⟨?_, ⟨w, hw, rfl⟩, hK⟩
    rw [cutFunction, D.collarFactor_eq_one hK, one_mul, D.slabFactor_slab,
      show (w.2 : ℝ) = e from hw, slabProfile, sq,
      show e * e = 1 by rcases he with rfl | rfl <;> norm_num, smoothTransition_half]
  have hl'Rp : ∀ s, l' s ∈ Rp := fun s => hRRp (hR₀R (hl' s))
  have hxR : xR ∈ Rp := l'.source ▸ hl'Rp 0
  obtain ⟨xt, Θ, hxt, hΘ⟩ := hp.exists_lifted_path (ContinuousMap.id M) θ (w := z) rfl
  replace hxt : p xt = xR := hxt
  have hzxt : JoinedIn (p ⁻¹' range D.slab) z xt :=
    ⟨Θ, fun s => show p (Θ s) ∈ range D.slab by rw [hΘ]; exact image_subset_range _ _ (hθ s)⟩
  have hl'g : hp.loopDeck (ContinuousMap.id M) (show ContinuousMap.id M xR = p xt from hxt.symm)
      (FundamentalGroup.fromPath (qmk l')) = g⁻¹ := by
    rw [← hlg, ← hp.loopDeck_conj (ContinuousMap.id M) (y := p z) (w := z) rfl
      (show ContinuousMap.id M xR = p xt from hxt.symm) θ Θ hΘ]
    refine congrArg _ ?_
    show ((qmk θ).trans (qmk l')).trans (qmk θ).symm = qmk l
    rw [hll']
    simp [← Path.Homotopic.Quotient.trans_assoc]
    rw [Path.Homotopic.Quotient.trans_assoc (qmk l), Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  -- from the raised band to the region
  obtain ⟨Γβ, hΓβ⟩ : JoinedIn (p ⁻¹' 𝒬) (r u) xt := by
    refine hrQ u xt huB hxu.target_mem.2 ?_ (hxt ▸ (hRpe _ hxR).2.2)
    exact (hxu.symm.mono fun w hw h => hw.2 (image_subset_range _ _ h)).trans
      (hside xt (hxt ▸ (hRpe _ hxR).2.1) hzxt).symm
  have hΓβι : ∀ s, p (Γβ s) ∈ range ι := fun s =>
    hsub _ (range_subset_iff.2 hΓβ) (isPreconnected_range
        (hp.isCoveringMap.continuous.comp Γβ.continuous))
      ⟨p (r u), ⟨0, congrArg p Γβ.source⟩, hηu ▸ mem_range_self _⟩ (mem_range_self s)
  have hxRι : xR ∈ range ι := by
    rw [← hxt, ← Γβ.target]
    exact hΓβι 1
  have hl'ι : ∀ s, l' s ∈ range ι := fun s =>
    hsub _ (range_subset_iff.2 fun v => (hRpe _ (hl'Rp v)).1.ge)
      (isPreconnected_range l'.continuous) ⟨xR, ⟨0, l'.source⟩, hxRι⟩ (mem_range_self s)
  let lY : Path (ρ xR) (ρ xR) := ⟨⟨fun s => ρ (l' s), hρc.comp_continuous l'.continuous hl'ι⟩,
    congrArg ρ l'.source, congrArg ρ l'.target⟩
  let βY : Path (η (1, 0)) (ρ xR) :=
    ⟨⟨fun s => ρ (p (Γβ s)),
        hρc.comp_continuous (hp.isCoveringMap.continuous.comp Γβ.continuous) hΓβι⟩,
      by show ρ (p (Γβ 0)) = η (1, 0); rw [Γβ.source, ← hηu, hρι],
      by show ρ (p (Γβ 1)) = ρ xR; rw [Γβ.target, hxt]⟩
  have hyR : ι (ρ xR) = p xt := (hιρ _ hxRι).trans hxt.symm
  have hlYg : hp.loopDeck ι hyR (FundamentalGroup.fromPath (qmk lY)) = g⁻¹ :=
    (hp.loopDeck_eq_of_comp ι hyR lY hxt.symm l' fun s => hιρ _ (hl'ι s)).trans hl'g
  have hlβ : FundamentalGroup.fromPath (((qmk βY).trans (qmk lY)).trans (qmk βY).symm) =
      AnnulusLemma.coreClass η ^ (-m) := hΦinj (by
    rw [map_zpow, hΦa]
    refine (hp.loopDeck_conj ι hηu hyR βY Γβ (fun s => (hιρ _ (hΓβι s)).symm)
      (FundamentalGroup.fromPath (qmk lY))).trans (hlYg.trans ?_)
    rw [hgm, zpow_neg])
  have hm : -m ≠ 0 := fun h => hg1 (by rw [hgm, neg_eq_zero.1 h, zpow_zero])
  -- the elements that fix the lifted part
  set StA := (MulAction.stabilizer (deckTransformations p) Q).comap (hp.loopDeck ι hηu)
  have hStA : ∀ {γ}, γ ∈ StA ↔ hp.loopDeck ι hηu γ • Q = Q := Iff.rfl
  have hmalY : ∀ (γ : FundamentalGroup Y (η (1, 0))) (i j : ℤ), i ≠ 0 →
      γ * AnnulusLemma.coreClass η ^ i * γ⁻¹ = AnnulusLemma.coreClass η ^ j → γ ∈ StA := by
    intro γ i j hi hij
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
    set t := hp.loopDeck ι hηu (FundamentalGroup.fromPath (qmk γ)) with ht
    have hij' : t * a₀ ^ i * t⁻¹ = a₀ ^ j := by
      have := congrArg (hp.loopDeck ι hηu) hij
      rw [map_mul, map_mul, map_inv, map_zpow, map_zpow, hΦa] at this
      exact this
    have hai : a₀ ^ i ≠ 1 := fun h =>
      htf a₀ ha₀1 (isOfFinOrder_iff_zpow_eq_one.2 ⟨i, hi, h⟩)
    have htC : t • C = C := smul_component_of_conj hmal hxO
      (fun h => hai (conj_eq_one_iff.1 (hij'.trans h))) (hfix haC.2 i) (hfix haC.2 j) hij'
    have hruP : connectedComponentIn (p ⁻¹' Sᶜ) (r u) = connectedComponentIn (p ⁻¹' Sᶜ) x :=
      (connectedComponentIn_eq_of_joinedIn ((hxu.mono fun _ hw => hw.1.2).trans
        (hrS u huB hxu.target_mem.1.2))).symm
    have htP : t • connectedComponentIn (p ⁻¹' Sᶜ) x = connectedComponentIn (p ⁻¹' Sᶜ) x := by
      rw [← hruP]
      refine hp.loopDeck_smul_component ι hηu γ fun s hs => ?_
      have h := hιQ (γ s)
      rw [mem_ofPred_eq, D.cutFunction_eq_zero hs] at h
      norm_num at h
    rw [hStA, ← image_smul]
    refine (D.twoSidedCut hS.1.1.isCompact).image_connectedComponentIn_preimage_diff hp (r u)
      (fun q => ?_) (D.eventually_twoSidedCut_mem_iff hS.1.1.isCompact hOB hO)
      (v := x) (fun w => honce w x) (mem_connectedComponentIn hxO) hxS t htC htP
    obtain ⟨V, hV, hqV, hVh⟩ := hp.exists_isOpen_paths_homotopic q
    exact ⟨V, hV.mem_nhds hqV, fun a l' hl' => hVh a a l' (Path.refl a)
      (fun v => hl' (mem_range_self v)) fun v => by simpa using hl' ⟨0, l'.source⟩⟩
  -- the annulus
  have hRpD : Rp ⊆ range D.slab := fun q hq => image_subset_range _ _ (hRpe q hq).2.1
  obtain ⟨T, E, rim, ν, i, j, hTs, hE0, hEB, hrimE, hrimR, hν, hi, hj, hij⟩ :=
    exists_parallel_annulus_of_region hY hρι hρc (F := {q | D.cutFunction q = 1 / 2}) hbd
      (fun B hB => hsub B fun q hq => (hB hq).ge) η hηe hηB hηo
      (fun h => htf a₀ ha₀1 (hΦa ▸ (hp.loopDeck ι hηu).isOfFinOrder h))
      hRc hR₀R hRRp (fun q hq => (hRpe q hq).1) hRpo hR₀o
      (fun w h => hoff w ((D.collar_mem_slab _ hcT).1 (hιη w ▸ hRpD h)))
      hRpinj hce hcRp hcoo hcinj hcR hcov hRpc hrim
      (A := StA) (b := bY) (hStA.2 (hΦa ▸ haC.1)) (hStA.2 (hΦb ▸ hbC))
      (fun γ hγ γ' hγ' => hΦinj (by
        obtain ⟨i, j, hi⟩ := hgen _ (hStA.1 hγ)
        obtain ⟨i', j', hi'⟩ := hgen _ (hStA.1 hγ')
        rw [map_mul, map_mul, hi, hi']
        exact ((((Commute.refl a₀).zpow_zpow i i').mul_right (hcomm.zpow_zpow i j')).mul_left
          ((hcomm.symm.zpow_zpow j i').mul_right ((Commute.refl b₀).zpow_zpow j j'))).eq))
      (fun γ hγ => by
        obtain ⟨i, j, hij⟩ := hgen _ (hStA.1 hγ)
        exact ⟨i, j, hΦinj (by rw [map_mul, map_zpow, map_zpow, hΦa, hΦb]; exact hij)⟩)
      (hbY.imp_left fun ⟨ξ, hξ, hξb⟩ => ⟨ξ, fun s => ⟨(hξ s).1, fun h => (hξ s).2
        (h.imp_left fun h => hRpD h)⟩, hξb⟩)
      hmalY lY (fun s => show ι (ρ (l' s)) ∈ R₀ by rw [hιρ _ (hl'ι s)]; exact hl' s)
      βY hm hlβ
  -- the strip over the annulus
  have hfoot : ∀ v, ∃ w, ι (E (v, 0)) = D.collar (⟨η₀ w, hη₀B w⟩, c) := fun v => by
    obtain ⟨w, hw⟩ := hE0 v
    exact ⟨w, (congrArg ι hw).trans (hιη w)⟩
  obtain ⟨w₀, hw₀⟩ := hfoot 1
  obtain ⟨a, Γa, ha, hΓa⟩ := hp.exists_lifted_path η₀
    (PathConnectedSpace.somePath ((1 : Circle), (0 : ℝ)) w₀) hu
  have hCa : connectedComponentIn (p ⁻¹' O) a = C := by
    rw [hCu]
    exact (connectedComponentIn_eq_of_joinedIn ⟨Γa, fun s =>
      show p (Γa s) ∈ O by rw [hΓa]; exact (hη₀O (mem_range_self _)).1⟩).symm
  obtain ⟨F, δ, hF, hδ, hδC⟩ := D.exists_lifted_strip hp hrδ hrp (O := O)
    (⟨fun v => ι (E v), by fun_prop⟩ : C(Circle × I, M))
    (fun v => (hfoot v).imp' (fun w => ⟨η₀ w, hη₀B w⟩)
      fun w hw => ⟨(hη₀O (mem_range_self w)).1, hw⟩)
    (a := a) (by
      show p a = D.proj (ι (E (1, 0)))
      rw [hw₀, D.isCollar.proj_apply, ha])
  rw [hCa] at hδC
  -- the far end
  obtain ⟨f, Γν, t, hΓν, htf', hconj⟩ := hp.exists_conj_of_lifted_rim ι
    (⟨fun θ => F (1, θ), by fun_prop⟩ : C(ℝ, W))
    (fun θ => by show p (F (1, θ)) = _; rw [hF, hrimE]; rfl)
    (δ := δ) (by show δ • F (1, 0) = F (1, 2 * π); rw [hδ]; simp) hyR ν hij
  rw [hlYg] at hconj
  have hgj : g⁻¹ ^ j ≠ 1 := fun h => htf g hg1
    (IsOfFinOrder.of_inv (isOfFinOrder_iff_zpow_eq_one.2 ⟨j, hj, h⟩))
  have hδi : δ⁻¹ ^ i ≠ 1 := fun h => hgj (conj_eq_one_iff.1 (hconj.symm.trans h))
  have hδ1 : δ ≠ 1 := fun h => hδi (by rw [h, inv_one, one_zpow])
  have hgC : g⁻¹ ^ j • C = C := by
    rw [inv_zpow', hgm, ← zpow_mul]
    exact hfix haC.2 _
  have htC : t • C = C := smul_component_of_conj hmal hxO hδi hgC
    (by rw [inv_zpow']; exact hfix hδC _) hconj.symm
  -- the surface at the far end
  obtain ⟨z', hz', hδz', μ, hμ⟩ := D.exists_lift_in_part_of_annulus hor hQ₀ hSQ hO hthin hmin
    hιs hρι hρ hιQ hopen hbd hTs E hEB he
    (fun v h => by
      obtain ⟨w, hw⟩ := hfoot v
      exact hoff w ((D.collar_mem_slab _ hcT).1 (hw ▸ image_subset_range _ _ h)))
    (fun v => by
      obtain ⟨w, hw⟩ := hfoot v
      rw [hw, D.isCollar.proj_apply]
      exact (hη₀O (mem_range_self w)).1)
    (fun v => by
      rw [← hrimE]
      obtain ⟨⟨q, hq, hqe⟩, hK⟩ := hRp (hrimR v)
      refine ⟨⟨q, ?_, hqe⟩, hK⟩
      show 0 < e * (q.2 : ℝ)
      rw [show (q.2 : ℝ) = e from hq]
      rcases he with rfl | rfl <;> norm_num)
    hp F hF hδ (htf δ hδ1)
  have hz'tC : z' ∈ t • C := by
    rw [htC, hCdef,
      hmal δ hδ1 x z' hxO hz'.2 hδC (by rw [← image_smul]; exact hδz')]
    exact mem_connectedComponentIn hz'.2
  have hjoin : JoinedIn (p ⁻¹' range D.slab) (t • z) z' := by
    obtain ⟨γ, hγ⟩ := hzxt.trans ⟨Γν, fun s => show p (Γν s) ∈ range D.slab by
      rw [hΓν]; exact hRpD (hν s)⟩
    refine JoinedIn.trans (y := F (1, 0))
      ⟨(γ.map t.1.continuous).cast rfl htf'.symm, fun s => ?_⟩
      ⟨μ, fun s => image_subset_range _ _ (hμ s)⟩
    show p (t • γ s) ∈ range D.slab
    rw [show p (t • γ s) = p (γ s) from t.2 _]
    exact hγ s
  obtain ⟨P₀, hP₀⟩ := D.exists_lift_level hp ⟨0, by norm_num⟩
  have hP₀fix : ∀ {w} (hw : p w ∈ range D.slab), p w ∈ S → P₀ ⟨w, hw⟩ = w := fun {w} hw hwS => by
    obtain ⟨q, hq, -, hfix⟩ := hP₀ ⟨w, hw⟩
    exact hfix (Subtype.ext (by
      rw [D.isOpenEmbedding.injective (hq.trans (D.slab_zero ⟨_, hwS⟩).symm)]))
  have hjS := joinedIn_map_subtype P₀ (B := p ⁻¹' S) (fun w => by
    obtain ⟨q, -, hPw, -⟩ := hP₀ w
    show p (P₀ w) ∈ S
    rw [hPw, D.slab_zero]
    exact q.1.2) hjoin
  rw [hP₀fix _ ((t.2 z).symm ▸ hz), hP₀fix _ hz'.1] at hjS
  have hz'S : z' ∈ connectedComponentIn (p ⁻¹' S) (t • z) := by
    rw [connectedComponentIn_eq_of_joinedIn hjS]
    exact mem_connectedComponentIn hz'.1
  rw [← image_connectedComponentIn_preimage t hz, image_smul,
    mem_smul_set_iff_inv_smul_mem] at hz'S
  exact Set.disjoint_left.1 hdisj hz'S (mem_smul_set_iff_inv_smul_mem.1 hz'tC)

end CutFrame

end Canon

end
