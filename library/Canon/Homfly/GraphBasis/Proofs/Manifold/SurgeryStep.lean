/-
One surgery changes the vector of a filling by a factor, up to the graph.
-/
import Canon.DGGPR.Proofs.Local.RowExistence
import Canon.Homfly.GraphBasis.Proofs.Manifold.CoreAvoid
import Canon.Homfly.GraphBasis.Proofs.Manifold.CoreGraph
import Canon.Homfly.GraphBasis.Proofs.Manifold.GraphMaps
import Canon.Homfly.GraphBasis.Proofs.Manifold.SurgeryMap
import Canon.Homfly.GraphBasis.Proofs.Manifold.TradeColumn
import Canon.Homfly.GraphBasis.Proofs.Setting
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# One surgery

If the loop of a colour has a non-zero value and a loop round a surgered tube may be traded for a
coupon beside the core, then the vector of a filling of the surgered manifold is a multiple of
the vector of a filling of the manifold before the surgery.

## Main definitions

* `SkeinStructure.GraphBasis.HasTradeLaw`: the law of the trade.

## Main results

* `SkeinStructure.GraphBasis.exists_filling_before_surgery`.
-/

open scoped Manifold ContDiff Topology Real
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function
open DGGPR.Spanning (IsSurgeryTrade IsCubeFamilyIn IsCubeFamily columnFigure columnSlab column)

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Box

variable {M N : ClosedOrientedManifold 2} {V : BordismB M N} {τ : Circle × ℂ → V.toOther.carrier}

/-- The closed part of a tube with both coordinates across it at most `r`. -/
def tubeBox (τ : Circle × ℂ → V.toOther.carrier) (r : ℝ) : Set V.carrier :=
  tubeCoord τ '' (Icc 0 (2 * π) ×ˢ (Icc (-r) r ×ˢ Icc (-r) r))

variable (hτ : Canon.IsOrientedTube V.toOther.orientation (Canon.coreCircle τ) τ)
include hτ

/-- Small coordinates across give points of the closed part. -/
theorem tubeCoord_mem_tubeBox {r : ℝ} {q : ℝ × ℝ × ℝ} (h₁ : |q.2.1| ≤ r) (h₂ : |q.2.2| ≤ r) :
    tubeCoord τ q ∈ tubeBox τ r :=
  ⟨(toIcoMod Real.two_pi_pos 0 q.1, q.2), ⟨Ico_subset_Icc_self (by
      simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 q.1), abs_le.1 h₁, abs_le.1 h₂⟩,
    (tubeCoord_eq_iff hτ).2 ⟨Real.Angle.coe_toIcoMod _ _, rfl⟩⟩

/-- The closed part is compact. -/
theorem isCompact_tubeBox (r : ℝ) : IsCompact (tubeBox τ r) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
    (contMDiff_tubeCoord hτ).continuous

/-- The core is the middle of the box. -/
theorem coreSet_subset_tubeBox {r : ℝ} (hr : 0 ≤ r) : coreSet τ ⊆ tubeBox τ r := by
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
  exact tubeCoord_mem_tubeBox hτ (q := (θ, 0, 0)) (by simpa using hr) (by simpa using hr)

/-- A point of the tube is on the core when its coordinates across vanish. -/
theorem tubeCoord_mem_coreSet_iff (q : ℝ × ℝ × ℝ) :
    tubeCoord τ q ∈ coreSet τ ↔ q.2 = 0 := by
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, e⟩
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
    exact ((tubeCoord_eq_iff hτ).1 (e.symm.trans (rfl : _ = tubeCoord τ (θ, 0, 0)))).2
  · intro h
    exact ⟨_, ⟨Circle.exp q.1, rfl⟩, by
      show _ = tubeCoord τ (q.1, q.2.1, q.2.2)
      rw [show q.2.1 = 0 from congrArg Prod.fst h, show q.2.2 = 0 from congrArg Prod.snd h]
      rfl⟩

/-- A closed set off the core is off a box about it. -/
theorem exists_tubeBox_disjoint {A : Set V.carrier} (hA : IsClosed A)
    (hd : Disjoint A (coreSet τ)) : ∃ r > (0 : ℝ), Disjoint A (tubeBox τ r) := by
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) (isCompact_singleton (x := ((0 : ℝ), (0 : ℝ))))
    (hA.isOpen_compl.preimage (contMDiff_tubeCoord hτ).continuous)
    fun q hq hqA => disjoint_left.1 hd hqA ((tubeCoord_mem_coreSet_iff hτ q).2 hq.2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  refine ⟨ε / 2, by positivity, disjoint_right.2 ?_⟩
  rintro _ ⟨q, ⟨hq1, hq2, hq3⟩, rfl⟩
  refine huv (a := q) ⟨hu hq1, hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  exact (max_le (abs_le.2 hq2) (abs_le.2 hq3)).trans_lt (half_lt_self hε)

end Box

section Support

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- A figure read off a set of inner points gives a graph off this set. -/
theorem disjoint_support_of_figure (T : CobordismGraph (S := S) (S' := S') W) {A : Set W.carrier}
    (hA : ∀ x ∈ A, (𝓡∂ (2 + 1)).IsInteriorPoint x) (h₁ : ∀ z ∈ T.figure.1, z.1 ∉ A)
    (h₂ : ∀ w ∈ T.figure.2, ∀ q, w.1 q ∉ A) : Disjoint T.support A := by
  have hb : ∀ y, W.boundaryMap y ∉ A := fun y hy =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hA _ hy)
      (show W.boundaryMap y ∈ (𝓡∂ (2 + 1)).boundary W.carrier by
        rw [← W.range_boundaryMap]; exact ⟨y, rfl⟩)
  refine disjoint_left.2 ?_
  rintro x ((hx | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩)
  · rw [T.iUnion_chart_image_support_eq] at hx
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · exact h₁ z hz
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
      exact h₂ w hw q
  · exact hb (.inl y)
  · exact hb (.inr y)

/-- The figure of a graph off a set is off this set. -/
theorem figure_notMem_of_chart (T : CobordismGraph (S := S) (S' := S') W) {A : Set W.carrier}
    (h : ∀ hne, ∀ p ∈ T.nhd, T.chart hne p ∉ A) :
    (∀ z ∈ T.figure.1, z.1 ∉ A) ∧ ∀ w ∈ T.figure.2, ∀ q, w.1 q ∉ A := by
  have key : ∀ x ∈ ⋃ hne, T.chart hne '' (T.diagram.support ∩ openCube), x ∉ A := fun x hx => by
    obtain ⟨hne, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact h hne p (T.support_subset_nhd hp)
  rw [T.iUnion_chart_image_support_eq] at key
  exact ⟨fun z hz => key _ (Or.inl ⟨z, hz, rfl⟩),
    fun w hw q => key _ (Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩))⟩

end Support

variable {k : Type w} [Field k] [BraidedCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}

/-- **The law of the trade** for the colours `G` and `A`: some coupon beside a core of colour `G`
stands, up to a factor, for the surgery along the tube. -/
def HasTradeLaw
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty) (G A : C) : Prop :=
  ∃ f : RibbonDiagramB.obj ((FreeMonoidalCategory.of (G, true)).tensor
      (FreeMonoidalCategory.of (A, true))) ⟶ RibbonDiagramB.obj
        ((FreeMonoidalCategory.of (G, true)).tensor (FreeMonoidalCategory.of (A, true))),
    ∀ {S : DecoratedSurface C} (V W : DecoratedCobordism DecoratedSurface.empty S)
      (τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier)
      (σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier)
      (ψ : V.toBordismB.carrier → W.toBordismB.carrier)
      (χ : ℝ × ℝ × ℝ → V.toBordismB.carrier) (U : Set (ℝ × ℝ × ℝ))
      (graph rest : BordismFigure C V.toBordismB.carrier),
      IsSurgeryTrade ((FreeMonoidalCategory.of (G, true)).tensor
        (FreeMonoidalCategory.of (A, true))) f G V W τ σ ψ χ U graph rest →
      (∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
        χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0)) →
      ∃ c : k, fillingVector map u W = c • fillingVector map u V

variable {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **One surgery.**  The vector of a filling of the surgered manifold is a multiple of the
vector of one of the manifold before the surgery. -/
theorem exists_filling_before_surgery (hT : IsLocalTheory θ obj map μ u) {G A : C}
    (htrade : HasTradeLaw map u G A) {a : k} (ha : a ≠ 0)
    (hloop : RibbonDiagramB.eval θ (loopExpr A) =
      a • RibbonDiagramB.eval θ (RibbonDiagramB.id FreeMonoidalCategory.unit))
    {S : DecoratedSurface C}
    {V V' : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
    {τ : Circle × ℂ → V.toOther.carrier} {σ : Circle × ℂ → V'.toOther.carrier}
    {f : V.toOther.carrier → V'.toOther.carrier}
    (h : V.toOther.IsSurgeryAlong V'.toOther (fun _ : Fin 1 => τ) (fun _ => σ) f)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) V') (n : ℤ) :
    ∃ (N : CobordismGraph (S := DecoratedSurface.empty) (S' := S) V) (c : k),
      fillingVector map u (⟨V', T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
        c • fillingVector map u (⟨V, N, n⟩ : DecoratedCobordism DecoratedSurface.empty S) := by
  obtain ⟨g, htrade⟩ := htrade
  have hτ := isOrientedTube_of_surgery h
  have : Nonempty V.carrier := ⟨V.toOtherPoint.symm (τ (1, 0))⟩
  set ψ := surgeryMap (V := V) (V' := V') f with hψdef
  -- the graph is moved off the new core
  set κ : ℝ → V'.carrier := fun s => V'.toOtherPoint.symm (σ (Circle.exp s, 0)) with hκdef
  have hκc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ κ :=
    V'.toOtherDiffeomorph.symm.contMDiff.comp
      ((h.gluing.newTube_isLocalDiffeomorph 0).contMDiff.comp
      (contMDiff_circleExp.prodMk contMDiff_const))
  have hrange : range κ = coreSet σ := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨Complex.arg z, by simp [hκdef, Circle.exp_arg]⟩
  have hσint : ∀ x ∈ coreSet σ, (𝓡∂ (2 + 1)).IsInteriorPoint x := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact isInteriorPoint_newTube h _
  have hσc : IsCompact (coreSet σ) := (isCompact_range ((h.gluing.newTube_isOpenEmbedding
    0).continuous.comp (continuous_id.prodMk continuous_const))).image
      V'.toOtherDiffeomorph.symm.continuous
  obtain ⟨e, he, hd⟩ := exists_bordismEquiv_disjoint_range T hκc (hrange ▸ hσc)
    fun s => hσint _ (hrange ▸ mem_range_self s)
  rw [hrange, ← T.support_map e he] at hd
  obtain ⟨T₂, hT₂, hav₂⟩ := exists_chart_notMem (T.map e he) hσc.isClosed hσint hd
  -- and carried back
  obtain ⟨T₀, hT₀, -, hT₀O⟩ := exists_pullback (S := DecoratedSurface.empty) (S' := S) (ψ := ψ)
    (O := (coreSet τ)ᶜ) (A := coreSet σ) (isClosed_coreSet h).isOpen_compl
    (fun x hx => isLocalDiffeomorphAt_surgeryMap h hx) (injOn_surgeryMap h)
    (fun x hx => preservesAt_surgeryMap h hx) (image_surgeryMap h)
    (boundaryMap_notMem_coreSet h) (surgeryMap_inCollar h) (surgeryMap_outCollar h) T₂ hav₂
  obtain ⟨h₀1, h₀2⟩ := figure_notMem_of_chart T₀ (A := coreSet τ) hT₀O
  obtain ⟨r, hr, hKd⟩ := exists_tubeBox_disjoint hτ T₀.isClosed_support
    (disjoint_support_of_figure T₀ (fun x hx => isInteriorPoint_of_mem_coreSet h hx) h₀1 h₀2)
  set K := tubeBox τ r with hKdef
  have hKint : ∀ x ∈ K, (𝓡∂ (2 + 1)).IsInteriorPoint x := by
    rintro _ ⟨q, -, rfl⟩
    exact isInteriorPoint_tube h _
  have hcoreK : coreSet τ ⊆ K := coreSet_subset_tubeBox hτ hr.le
  obtain ⟨T₃, hT₃, hT₃K⟩ := exists_chart_notMem T₀ (isCompact_tubeBox hτ r).isClosed hKint hKd
  obtain ⟨h₃1, h₃2⟩ := figure_notMem_of_chart T₃ hT₃K
  -- the loop and the core
  set Bx : Set (ℝ × ℝ × ℝ) := Ioo (-1 / 4) (5 / 4) ×ˢ (Ioo (-1 / 8) (5 / 4) ×ˢ Ioo (-2) 3)
  have hBx : ∀ p ∈ Bx, loopMap τ r p ∈ K ∧ loopMap τ r p ∉ coreSet τ := fun p hp => by
    obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, -⟩ := hp
    refine ⟨tubeCoord_mem_tubeBox hτ (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩), fun hm => ?_⟩
    iterate 4 (show _ ≤ _; nlinarith)
    have h0 := congrArg Prod.snd ((tubeCoord_mem_coreSet_iff hτ _).1 hm)
    simp only [Prod.snd_zero] at h0
    nlinarith
  have hcube : openCube ⊆ Bx := fun p ⟨⟨⟨hx, hx'⟩, hy, hy'⟩, ht, ht'⟩ =>
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  set Q : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
  have hQBx : Q ⊆ Bx := fun p ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, ht, ht'⟩ =>
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hQc : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcubeQ : openCube ⊆ Q := fun p hp =>
    ⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2, Ioo_subset_Icc_self hp.2⟩
  have hBt : ∀ p ∈ Bx, p ∈ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (-2 : ℝ) 3} := fun p hp => hp.2.2
  obtain ⟨Tc, hTc, hTcK⟩ := exists_coreGraph (S := DecoratedSurface.empty) (S' := S) hτ G
    (show 0 < r / 24 by positivity)
  obtain ⟨T₄, hT₄1, hT₄2⟩ := CobordismGraph.exists_union T₃ Tc fun h₁ h₂ p hp q hq heq => by
    obtain ⟨b, hb, hb1, hb2⟩ := hTcK h₂ q hq
    exact hT₃K h₁ p hp (heq.trans hb ▸ tubeCoord_mem_tubeBox hτ
      (hb1.le.trans (by linarith)) (hb2.le.trans (by linarith)))
  set KL := loopMap τ r '' Q with hKL
  have hKLc : IsCompact KL := hQc.image (contMDiff_loopMap hτ).continuous
  have hKLK : KL ⊆ K := image_subset_iff.2 fun p hp => (hBx p (hQBx hp)).1
  obtain ⟨T₅, hT₅, hT₅L⟩ := exists_chart_notMem T₄ hKLc.isClosed (fun x hx => hKint x (hKLK hx))
    (disjoint_support_of_figure T₄ (fun x hx => hKint x (hKLK hx))
      (fun z hz hzL => by
        rw [hT₄1, hTc] at hz
        rcases hz with hz | hz
        · exact h₃1 z hz (hKLK hzL)
        · obtain ⟨p, hp, hpe⟩ := hzL
          obtain ⟨_, ⟨y, rfl⟩, hy⟩ : z.1 ∈ coreSet τ := by
            obtain ⟨s, -, -, -, -, -, rfl⟩ := hz
            exact ⟨_, ⟨_, rfl⟩, rfl⟩
          exact (hBx p (hQBx hp)).2 (hpe ▸ ⟨_, ⟨y, rfl⟩, hy⟩))
      (fun w hw q hqL => by
        rw [hT₄2, hTc] at hw
        exact hw.elim (fun hw => h₃2 w hw q (hKLK hqL)) (notMem_empty w)))
  obtain ⟨TL, hTL, hTLc⟩ := exists_loopGraph (S := DecoratedSurface.empty) (S' := S) (W := V) A
    (φ := loopMap τ r) (contMDiff_loopMap hτ).contMDiffOn
    ((injOn_loopMap hτ hr.ne').mono fun p hp => hBt p (hcube hp))
    fun p _ => preservesAt_loopMap hτ hr.ne' p
  obtain ⟨T₆, hT₆1, hT₆2⟩ := CobordismGraph.exists_union T₅ TL fun h₁ h₂ p hp q hq heq =>
    hT₅L h₁ p hp (heq ▸ image_mono hcubeQ (hTLc h₂ q hq))
  -- the same in the surgered manifold
  set φ := ψ ∘ loopMap τ r with hφdef
  have hφd : ∀ p ∈ Bx, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ p := fun p hp =>
    (isLocalDiffeomorphAt_surgeryMap h (hBx p hp).2).contMDiffAt.comp p
      (contMDiff_loopMap hτ).contMDiffAt
  have hφo : ∀ p ∈ Bx, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt V'.orientation φ p := fun p hp =>
    (preservesAt_surgeryMap h (hBx p hp).2).comp (preservesAt_loopMap hτ hr.ne' p)
      ((isLocalDiffeomorphAt_surgeryMap h (hBx p hp).2).mdifferentiableAt (by simp))
      ((contMDiff_loopMap hτ).mdifferentiableAt (by simp))
  have hφi : InjOn φ Bx := fun p hp q hq e' => injOn_loopMap hτ hr.ne' (hBt p hp) (hBt q hq)
    (injOn_surgeryMap h (hBx p hp).2 (hBx q hq).2 e')
  have hψK : ∀ x ∈ KL, (𝓡∂ (2 + 1)).IsInteriorPoint (ψ x) := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hx
    exact ((isLocalDiffeomorphAt_surgeryMap h (hBx p (hQBx hp)).2).isInteriorPoint_iff
      (by simp)).1 (hKint _ (hBx p (hQBx hp)).1)
  have hfig₂ : T₂.figure = T₃.figure.map ψ := by rw [hT₃, hT₀]
  have h₂1 : ∀ z ∈ T₂.figure.1, ∀ x ∈ K, x ∉ coreSet τ → z.1 ≠ ψ x := fun z hz x hx hxc e' => by
    rw [hfig₂] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    exact h₃1 z' hz' (injOn_surgeryMap h (fun hm => h₃1 z' hz' (hcoreK hm)) hxc e' ▸ hx)
  have h₂2 : ∀ w ∈ T₂.figure.2, ∀ q, ∀ x ∈ K, x ∉ coreSet τ → w.1 q ≠ ψ x :=
    fun w hw q x hx hxc e' => by
      rw [hfig₂] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact h₃2 w' hw' q (injOn_surgeryMap h (fun hm => h₃2 w' hw' q (hcoreK hm)) hxc e' ▸ hx)
  have hψKc : IsCompact (ψ '' KL) := hKLc.image_of_continuousOn fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hx
    exact (isLocalDiffeomorphAt_surgeryMap h
      (hBx p (hQBx hp)).2).contMDiffAt.continuousAt.continuousWithinAt
  have hψKint : ∀ x ∈ ψ '' KL, (𝓡∂ (2 + 1)).IsInteriorPoint x := by
    rintro _ ⟨x, hx, rfl⟩
    exact hψK x hx
  obtain ⟨T₂', hT₂', hav'⟩ := exists_chart_notMem T₂ hψKc.isClosed hψKint
    (disjoint_support_of_figure T₂ hψKint
      (fun z hz ⟨x, ⟨p, hp, hpx⟩, hx⟩ => h₂1 z hz x (hpx ▸ (hBx p (hQBx hp)).1)
        (hpx ▸ (hBx p (hQBx hp)).2) hx.symm)
      fun w hw q ⟨x, ⟨p, hp, hpx⟩, hx⟩ => h₂2 w hw q x (hpx ▸ (hBx p (hQBx hp)).1)
        (hpx ▸ (hBx p (hQBx hp)).2) hx.symm)
  obtain ⟨TL', hTL', hTLc'⟩ := exists_loopGraph (S := DecoratedSurface.empty) (S' := S) (W := V') A
    (φ := φ) (fun p hp => (hφd p (hcube hp)).contMDiffWithinAt) (hφi.mono hcube)
    fun p hp => hφo p (hcube hp)
  obtain ⟨T₇, hT₇1, hT₇2⟩ := CobordismGraph.exists_union T₂' TL' fun h₁ h₂ p hp q hq heq => by
    obtain ⟨x, hx, hxe⟩ := hTLc' h₂ q hq
    exact hav' h₁ p hp (heq.trans hxe.symm ▸
      mem_image_of_mem ψ (mem_image_of_mem _ (hcubeQ hx)))
  set L₀ := (Figure.image (𝓡∂ (2 + 1)) (loopMap τ r) (loopExpr A).figure).1
  have hL2 : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
      (χ : ℝ × ℝ × ℝ → Y) (E : Figure C), E.2 = ∅ → (Figure.image (𝓡∂ (2 + 1)) χ E).2 = ∅ :=
    fun χ E hE => eq_empty_iff_forall_notMem.2 fun z ⟨w, hw, _⟩ => notMem_empty w (hE ▸ hw)
  have hfig₇ : T₇.figure = BordismFigure.map ψ (T₃.figure.1 ∪ L₀, T₃.figure.2) := by
    refine Prod.ext ?_ ?_
    · rw [hT₇1, hT₂', hfig₂, hTL']
      show _ = (fun z => _) '' (T₃.figure.1 ∪ L₀)
      rw [image_union]
      refine congrArg₂ (· ∪ ·) rfl ?_
      simp only [L₀, Figure.image, image_image]
      refine image_congr fun w hw => (map_pushPoint w ?_ ?_).symm
      · exact (isLocalDiffeomorphAt_surgeryMap h
          (hBx _ (hcube (loopExpr_mem_openCube A hw))).2).mdifferentiableAt (by simp)
      · exact (contMDiff_loopMap hτ).mdifferentiableAt (by simp)
    · rw [hT₇2, hT₂', hfig₂, hTL', hL2 _ _ (loopExpr_figure_snd A), union_empty]
      rfl
  -- the coupon
  set χ := tradeColumn τ r with hχdef
  set core := DGGPR.Spanning.coreFigure (fun q => V.toOtherPoint.symm (τ q)) G with hcoredef
  let R := (FreeMonoidalCategory.of (G, true)).tensor (FreeMonoidalCategory.of (A, true))
  let rest : BordismFigure C V.carrier :=
    ({z ∈ T₃.figure.1 ∪ L₀ ∪ core.1 | z.1 ∉ χ '' columnSlab}, T₃.figure.2)
  have hcol : ∀ p ∈ tradeDomain, χ p ∈ K := fun p hp => by
    obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, -⟩ := hp
    refine tubeCoord_mem_tubeBox hτ (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩)
    iterate 4 (show _ ≤ _; nlinarith)
  have hidfig : T₃.figure.1 ∪ L₀ ∪ core.1 =
      rest.1 ∪ (Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (RibbonDiagramB.id R))).1 := by
    ext z
    constructor
    · intro hz
      by_cases hzc : z.1 ∈ χ '' columnSlab
      · refine Or.inr ((mem_tradeColumn_iff hτ hr G A z).1 ⟨?_, hzc⟩)
        rcases hz with (hz | hz) | hz
        · obtain ⟨p, hp, hpe⟩ := hzc
          exact (h₃1 z hz (hpe ▸ hcol p (column_subset_tradeDomain
            (DGGPR.Spanning.columnSlab_subset_column hp)))).elim
        · exact Or.inr hz
        · exact Or.inl hz
      · exact Or.inl ⟨hz, hzc⟩
    · rintro (hz | hz)
      · exact hz.1
      · rcases ((mem_tradeColumn_iff hτ hr G A z).2 hz).1 with hz | hz
        · exact Or.inr hz
        · exact Or.inl (Or.inr hz)
  have hid2 : (Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (RibbonDiagramB.id R))).2 = ∅ :=
    hL2 _ _ (congrArg Prod.snd (DGGPR.Spanning.columnFigure_id R))
  have hrestc : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column := fun w hw q ⟨p, hp, hpe⟩ =>
    h₃2 w hw q (hpe ▸ hcol p (column_subset_tradeDomain hp))
  have hfamR : IsCubeFamilyIn (fun _ : Unit => (⟨V, T₆, n⟩ : DecoratedCobordism _ S))
      (fun _ => RibbonDiagramB.id R) V χ tradeDomain rest n := by
    refine ⟨isOpen_tradeDomain, column_subset_tradeDomain, (contMDiff_tradeColumn hτ).contMDiffOn,
      injOn_tradeColumn hτ hr.ne', fun p _ => preservesAt_tradeColumn hτ hr.ne' p,
      fun z hz => hz.2, hrestc, fun _ => ⟨_, CGP.isBordismEquiv_refl V, rfl, ?_⟩⟩
    rw [Diffeomorph.coe_refl, BordismFigure.map_id_eq]
    refine Prod.ext ?_ ?_
    · rw [hT₆1, hT₅, hT₄1, hTc, hTL]
      exact (union_right_comm _ _ _).trans hidfig
    · rw [hT₆2, hT₅, hT₄2, hTc, hTL, hL2 _ _ (loopExpr_figure_snd A), union_empty]
      show T₃.figure.2 ∪ ∅ = rest.2 ∪ _
      rw [hid2]
  obtain ⟨W₁, hW₁⟩ := DGGPR.Spanning.exists_couponMember_of_row (G, true) (A, true) g _ _ _ _ _ _
    hfamR
  obtain ⟨e₁, he₁, -, hN⟩ := hW₁.member ()
  refine ⟨W₁.graph.map e₁ he₁, ?_⟩
  have hcore : Canon.coreCircle (fun q => V.toOtherPoint.symm (τ q)) = coreSet τ := by
    rw [coreSet, Canon.coreCircle, Canon.coreCircle, ← range_comp]
    rfl
  have htr : IsSurgeryTrade R g G (⟨V, W₁.graph.map e₁ he₁, n⟩ : DecoratedCobordism _ S)
      (⟨V', T₇, n⟩ : DecoratedCobordism _ S) (fun _ q => V.toOtherPoint.symm (τ q))
      (fun _ q => V'.toOtherPoint.symm (σ q)) ψ χ tradeDomain
      (T₃.figure.1 ∪ L₀, T₃.figure.2) rest := by
    refine ⟨?_, isOpen_tradeDomain, column_subset_tradeDomain,
      (contMDiff_tradeColumn hτ).contMDiffOn, injOn_tradeColumn hτ hr.ne',
      fun p _ => preservesAt_tradeColumn hτ hr.ne' p, fun z hz => hz.2, hrestc, ?_, ?_,
      hfig₇.symm, Prod.ext ?_ ?_, (W₁.graph.figure_map e₁ he₁).trans hN⟩
    · simpa [hψdef, surgeryMap] using h
    · intro z hz
      rw [hcore]
      rcases hz with hz | hz
      · exact fun hm => h₃1 z hz (hcoreK hm)
      · obtain ⟨w, hw, rfl⟩ := hz
        exact (hBx _ (hcube (loopExpr_mem_openCube A hw))).2
    · intro w hw q
      rw [hcore]
      exact fun hm => h₃2 w hw q (hcoreK hm)
    · exact hidfig
    · show T₃.figure.2 ∪ core.2 = rest.2 ∪ _
      rw [hid2, show core.2 = ∅ from rfl]
  obtain ⟨c, hc⟩ := htrade _ _ _ _ _ _ _ _ _ htr fun t _ => by
    rw [hcore, hχdef, tradeColumn, tradeColumn, loopMap, loopMap, tubeCoord_mem_coreSet_iff hτ,
      tubeCoord_mem_coreSet_iff hτ]
    refine ⟨by norm_num, fun h0 => ?_⟩
    have h1 := congrArg Prod.snd h0
    norm_num at h1
    linarith
  -- substitution of the empty drawing for the loop
  have hcolBx : column ⊆ Bx := fun p ⟨⟨⟨hx, hx'⟩, hy, hy'⟩, ht, ht'⟩ =>
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hfam : IsCubeFamily
      (![(⟨V', T₂', n⟩ : DecoratedCobordism _ S), ⟨V', T₇, n⟩] : Fin 2 → _)
      ![RibbonDiagramB.id FreeMonoidalCategory.unit, loopExpr A] := by
    refine ⟨V', φ, Bx, T₂.figure, n, isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo), hcolBx,
      fun p hp => (hφd p hp).contMDiffWithinAt, hφi, hφo, ?_, ?_, fun i => ?_⟩
    · rintro z hz ⟨p, hp, hpe⟩
      have hp' := hcolBx (DGGPR.Spanning.columnSlab_subset_column hp)
      exact h₂1 z hz _ (hBx p hp').1 (hBx p hp').2 hpe.symm
    · rintro w hw q ⟨p, hp, hpe⟩
      exact h₂2 w hw q _ (hBx p (hcolBx hp)).1 (hBx p (hcolBx hp)).2 hpe.symm
    · match i with
      | 0 =>
        refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl V', rfl, ?_⟩
        refine (BordismFigure.map_id_eq T₂'.figure).trans ?_
        rw [hT₂']
        show _ = T₂.figure ⊔ Figure.image (𝓡∂ (2 + 1)) φ (columnFigure (RibbonDiagramB.id _))
        rw [columnFigure_id_unit]
        refine Prod.ext ?_ ?_
        · simp [Figure.image]
        · simp [Figure.image]
      | 1 =>
        refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl V', rfl, ?_⟩
        refine (BordismFigure.map_id_eq T₇.figure).trans ?_
        show _ = T₂.figure ⊔ Figure.image (𝓡∂ (2 + 1)) φ (columnFigure (loopExpr A))
        rw [columnFigure_loopExpr]
        refine Prod.ext ?_ ?_
        · rw [hT₇1, hT₂', hTL']
          rfl
        · rw [hT₇2, hT₂', hTL']
          rfl
  have hsub := hT.substitution ![a, -1] (by
    simp [Fin.sum_univ_two, hloop]) _ hfam
  rw [Fin.sum_univ_two] at hsub
  have hW : fillingVector map u (⟨V', T, n⟩ : DecoratedCobordism _ S) =
      fillingVector map u (⟨V', T₂', n⟩ : DecoratedCobordism _ S) :=
    congrArg (fun m => (u.hom ≫ m).hom (1 : k)) (hT.functor.map_congr _ _
      ⟨e, he, by show T.figure.map e = T₂'.figure; rw [hT₂', hT₂, T.figure_map e he], rfl⟩)
  refine ⟨a⁻¹ * c, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul] at hsub
  rw [hW, mul_smul, ← hc, ← sub_eq_zero.1 ((sub_eq_add_neg _ _).trans hsub), smul_smul,
    inv_mul_cancel₀ ha, one_smul]

end SkeinStructure.GraphBasis

end
