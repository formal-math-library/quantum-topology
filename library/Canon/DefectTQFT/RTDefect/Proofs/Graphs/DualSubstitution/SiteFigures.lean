/-
The figure of a filling in a thickened surface, and substitution in one of its sites.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Graphs.Substitution
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.FilledGraph
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.Values

/-!
# Fillings in a thickened surface

In a thickening of the surface the flat graph of a filling shows the middle parts of the curves
and, over every site, the column of the sketch of its data.  Data which may be substituted for one
another in one site therefore give graphs with one map.

## Main results

* `FieldTheoryResults.RTDefect.LegSystem.Filling.thickenedFigure_eq`: the figure, split at one site.
* `FieldTheoryResults.RTDefect.LegSystem.Filling.map_eq_of_isSubstitute`: one map.
-/

open Set Filter Topology CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.RTDefect DGGPR
open RibbonGraphB (level unitSquare IsSameCoupon Figure)
open DefectTQFT.RT (drawingColumn)
open DGGPR.Spanning (column columnSlab)
open LatticeConjectures.Skein (IsSpaceChart)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {F : BordismB.ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {C : Type u} {Φ : F.carrier × ℝ → X}

/-- The coloured points at the time `s` of a curve in a thickened surface. -/
def curveClass (Φ : F.carrier × ℝ → X) (γ : ℝ → F.carrier) (s : ℝ) (Y : C) :
    Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨Φ (γ s, 0), a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (γ u, 0)) s 1,
      b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Φ (γ s, t)) 0 1 +
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (γ u, 0)) s 1, Y⟩}

/-- The coloured points see a curve near the time only. -/
theorem curveClass_congr {γ γ' : ℝ → F.carrier} {s : ℝ} (h : γ =ᶠ[𝓝 s] γ') (Y : C) :
    curveClass Φ γ s Y = curveClass Φ γ' s Y := by
  have h' : (fun u => Φ (γ u, (0 : ℝ))) =ᶠ[𝓝 s] fun u => Φ (γ' u, (0 : ℝ)) :=
    h.mono fun u hu => congrArg (fun y => Φ (y, (0 : ℝ))) hu
  have gen : ∀ (x x' : X) (v v' w w' : EuclideanSpace ℝ (Fin (2 + 1))), x = x' → v = v' → w = w' →
      {z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C |
        ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = ⟨x, a • v, b • w + c • v, Y⟩} =
      {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = ⟨x', a • v', b • w' + c • v', Y⟩} := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  exact gen _ _ _ _ _ _ h'.self_of_nhds (DFunLike.congr_fun h'.mfderiv_eq (1 : ℝ))
    (congrArg (fun y => (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Φ (y, t)) 0 1 :
      EuclideanSpace ℝ (Fin (2 + 1)))) h.self_of_nhds)

/-- A change of parameter upwards keeps the coloured points. -/
theorem curveClass_comp [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    (hΦ : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ)
    {γ : ℝ → F.carrier} (hγ : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ) {θ : ℝ → ℝ} {θ' s : ℝ}
    (hθ : HasDerivAt θ θ' s) (hpos : 0 < θ') (Y : C) :
    curveClass Φ (fun u => γ (θ u)) s Y = curveClass Φ γ (θ s) Y := by
  have hg := (hΦ.comp (hγ.prodMk (contMDiff_const (c := (0 : ℝ))))).mdifferentiableAt (x := θ s)
    (n := ∞) (by simp)
  have h := hg.hasMFDerivAt.comp s hθ.hasFDerivAt.hasMFDerivAt
  have e : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (γ (θ u), 0)) s (1 : ℝ) =
      θ' • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (γ u, 0)) (θ s) (1 : ℝ) := by
    refine (DFunLike.congr_fun h.mfderiv (1 : ℝ)).trans ?_
    refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (γ u, 0)) (θ s))
      (?_ : _ = θ' • (1 : ℝ))) (map_smul _ _ _)
    show (1 : ℝ) • θ' = θ' • (1 : ℝ)
    simp
  have gen : ∀ (x : X) (v v' w : EuclideanSpace ℝ (Fin (2 + 1))), v = θ' • v' →
      {z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C |
        ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = ⟨x, a • v, b • w + c • v, Y⟩} =
      {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = ⟨x, a • v', b • w + c • v', Y⟩} := by
    rintro x _ v' w rfl
    ext z
    simp only [mem_ofPred_eq, smul_smul]
    constructor
    · rintro ⟨a, ha, b, hb, c, rfl⟩
      exact ⟨a * θ', mul_pos ha hpos, b, hb, c * θ', rfl⟩
    · rintro ⟨a, ha, b, hb, c, rfl⟩
      refine ⟨a / θ', div_pos ha hpos, b, hb, c / θ', ?_⟩
      rw [div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne']
  exact gen _ _ _ _ e

/-- The coordinates of a column over a site. -/
def turn (p : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  (p.2, p.1 - 1 / 2)

/-- The derivative of the coordinates of a column. -/
theorem hasMFDerivAt_turn (p : ℝ × ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) turn p
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) :=
  ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.hasMFDerivAt).prodMk
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.sub_const (1 / 2)).hasMFDerivAt)

/-- Space is the plane of its last two coordinates followed by the line of the first. -/
theorem preservesAt_turn (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).prod
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)) turn p := by
  have h3 : 2 + 1 = Module.finrank ℝ ((ℝ × ℝ) × ℝ) := by simp [Module.finrank_prod]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 2 + 1) RibbonGraphB.finrank_space
    h3.symm (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord)
    (((Module.Basis.finTwoProd ℝ).prod (Module.Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv)
    rfl (planeLine_toFun _ h3) ?_
  have h0 : finSumFinEquiv.symm (0 : Fin (2 + 1)) = (Sum.inl 0 : Fin 2 ⊕ Fin 1) := by decide
  have h1 : finSumFinEquiv.symm (1 : Fin (2 + 1)) = (Sum.inl 1 : Fin 2 ⊕ Fin 1) := by decide
  have h2 : finSumFinEquiv.symm (2 : Fin (2 + 1)) = (Sum.inr 0 : Fin 2 ⊕ Fin 1) := by decide
  have key : 0 < (((Module.Basis.finTwoProd ℝ).prod (Module.Basis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv).det fun i =>
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
          (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord i) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, h0, h1, h2, RibbonGraphB.spaceCoord,
      Module.Basis.coe_ofEquivFun]
  exact key.trans_eq (congrArg _ (funext fun i =>
    (DFunLike.congr_fun (hasMFDerivAt_turn p).mfderiv _).symm))

namespace LegSystem

variable {E S : Type} (L : LegSystem F E S) [Category.{v} C] [MonoidalCategory C] {A : C}

/-- The chart of space over a site. -/
def siteChart (Φ : F.carrier × ℝ → X) (t : S) (p : ℝ × ℝ × ℝ) : X :=
  Φ (L.site t p.2, p.1 - 1 / 2)

variable [IsManifold (𝓡∂ (2 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}

/-- The chart of a site is a chart of space. -/
theorem isSpaceChart_siteChart (hΦ : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ)
    (hinj : Function.Injective Φ)
    (hpos : ∀ p, (F.orientation.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)
      ).PreservesAt o Φ p) (t : S) :
    IsSpaceChart o (L.siteChart Φ t) univ where
  isOpen := isOpen_univ
  contMDiffOn := (hΦ.comp (((L.site_smooth t).comp contDiff_snd.contMDiff).prodMk
    (contDiff_fst.sub contDiff_const).contMDiff)).contMDiffOn
  injOn p _ q _ h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj h)
    exact Prod.ext (by linarith) (L.site_injective _ _ _ _ h1).2
  preservesAt p _ := by
    have hm : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
        (Prod.map (L.site t) id) (turn p) :=
      ((L.site_smooth t).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id
    have hM := hm.comp p (hasMFDerivAt_turn p).mdifferentiableAt
    refine Manifold.Orientation.PreservesAt.comp (o' := F.orientation.prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)) (f := Prod.map (L.site t) id ∘ turn)
      (hpos _) ?_ (hΦ.mdifferentiableAt (by simp)) hM
    exact Manifold.Orientation.PreservesAt.comp
      ((L.site_positive t _).prodMap (Manifold.Orientation.preservesAt_id _ _)
        ((L.site_smooth t).mdifferentiableAt (by simp)) mdifferentiableAt_id)
      (preservesAt_turn p) hm (hasMFDerivAt_turn p).mdifferentiableAt

omit [Category.{v} C] [MonoidalCategory C] in
/-- A vertical point of the chart of a site shows a point of a straight line of the site. -/
theorem image_figureClass (hΦ : IsThickening o Φ) (t : S) (x u : ℝ) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
      (⟨L.siteChart Φ t z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (L.siteChart Φ t) z.1 z.2.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (L.siteChart Φ t) z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      DefectTQFT.FRS.figureClass (1 / 2, x, u) (0, 0, 1) (1, 0, 0) A =
    curveClass Φ (fun v => L.site t (x, v)) u A := by
  set p : ℝ × ℝ × ℝ := (1 / 2, x, u)
  set γ : ℝ → F.carrier := fun v => L.site t (x, v)
  have hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ u :=
    ((L.site_smooth t).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt
      (n := ∞) (by simp)
  have hline := ((L.site_smooth t).mdifferentiableAt (x := (x, u)) (by simp)).hasMFDerivAt.comp u
    ((hasDerivAt_const u x).prodMk (hasDerivAt_id u)).hasFDerivAt.hasMFDerivAt
  have hγd : mfderiv 𝓘(ℝ) (𝓡 2) γ u (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (L.site t) (x, u) ((0 : ℝ), (1 : ℝ)) := by
    refine (DFunLike.congr_fun hline.mfderiv (1 : ℝ)).trans
      (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (L.site t) (x, u)) ?_)
    show (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ))
    simp
  have hm : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map (L.site t) id) (turn p) :=
    ((L.site_smooth t).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id
  have hbase : (Prod.map (L.site t) id ∘ turn) p = (γ u, 0) :=
    Prod.ext rfl (show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num)
  have hχ : ∀ v : ℝ × ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (L.siteChart Φ t) p v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) Φ (γ u, 0)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (L.site t) (x, u) v.2, v.1) := by
    intro v
    have h2 := hm.hasMFDerivAt.comp p (hasMFDerivAt_turn p)
    have h1 := (hΦ.1.mdifferentiableAt (x := (Prod.map (L.site t) id ∘ turn) p)
      (by simp)).hasMFDerivAt.comp p h2
    refine (DFunLike.congr_fun h1.mfderiv v).trans ?_
    rw [hbase]
    refine congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) Φ (γ u, 0)) ?_
    rw [mfderiv_prodMap ((L.site_smooth t).mdifferentiableAt (by simp)) mdifferentiableAt_id]
    refine Prod.ext rfl ?_
    show mfderiv 𝓘(ℝ) 𝓘(ℝ) id ((1 / 2 : ℝ) - 1 / 2) v.1 = v.1
    rw [mfderiv_id]
    rfl
  have ht : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (L.siteChart Φ t) p ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :
      EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun v => Φ (γ v, 0)) u (1 : ℝ) := by
    rw [hχ, mfderiv_thickened_curve (hΦ.1.mdifferentiableAt (by simp)) hγ, hγd]
  have hn : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (L.siteChart Φ t) p ((1 : ℝ), (0 : ℝ), (0 : ℝ)) :
      EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun v => Φ (γ u, v)) 0 (1 : ℝ) := by
    rw [hχ, mfderiv_thickened_fibre (hΦ.1.mdifferentiableAt (by simp))]
    refine congrArg _ (Prod.ext ?_ rfl)
    exact map_zero _
  have hpt : L.siteChart Φ t p = Φ (γ u, 0) := congrArg Φ hbase
  have key : ∀ a b c : ℝ,
      (⟨L.siteChart Φ t p,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (L.siteChart Φ t) p
          (a • ((0 : ℝ), (0 : ℝ), (1 : ℝ))),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (L.siteChart Φ t) p
          (b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ))), A⟩ :
        Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      ⟨Φ (γ u, 0), a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun v => Φ (γ v, 0)) u 1,
        b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun v => Φ (γ u, v)) 0 1 +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun v => Φ (γ v, 0)) u 1, A⟩ := fun a b c => by
    refine Sigma.ext hpt (heq_of_eq ?_)
    exact Prod.ext ((map_smul _ _ _).trans (congrArg (a • ·) ht))
      (Prod.ext ((map_add _ _ _).trans (congrArg₂ (· + ·)
        ((map_smul _ _ _).trans (congrArg (b • ·) hn))
        ((map_smul _ _ _).trans (congrArg (c • ·) ht)))) rfl)
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, c, key a b c⟩
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨a, ha, b, hb, c, rfl⟩, key a b c⟩

/-- The points over a site of the ribbons of data. -/
def sitePoints (Φ : F.carrier × ℝ → X) (t : S) (T : StraightData A) (I : Set ℝ) :
    Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ r, ∃ u ∈ Icc (T.levels r).1 (T.levels r).2, u ∈ I ∧
    z ∈ curveClass Φ (fun v => L.site t (T.place r, v)) u A}

/-- The rectangles over a site of data. -/
def siteCoupons (Φ : F.carrier × ℝ → X) (t : S) (T : StraightData A) :
    Set ((unitSquare → X) × Arrow C) :=
  {w | ∃ d, w.2 = Arrow.mk (T.morph d) ∧ IsSameCoupon (fun q : unitSquare =>
    Φ (L.site t ((T.rect d).1.1 + ((T.rect d).1.2 - (T.rect d).1.1) * (q : ℝ × ℝ).1,
      (T.rect d).2.1 + ((T.rect d).2.2 - (T.rect d).2.1) * (q : ℝ × ℝ).2), 0)) w.1}

/-- The middle parts of the curves. -/
def middlePoints (Φ : F.carrier × ℝ → X) (Y : C) :
    Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ e, ∃ s ∈ Icc (L.window e false) (L.window e true), z ∈ curveClass Φ (L.core e) s Y}

/-- The straight ends over a site beyond its column. -/
def farPoints (Φ : F.carrier × ℝ → X) (t : S) (Y : C) :
    Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ e b, L.siteOf e b = t ∧
    ∃ u, (if b then u ∈ Ioc (-(3 / 2) : ℝ) (-1) else u ∈ Ico (2 : ℝ) (5 / 2)) ∧
      z ∈ curveClass Φ (fun v => L.site t (L.place e b, v)) u Y}

namespace Filling

variable {L} (R : L.Filling A) [RightRigidCategory C] [Finite E] [Finite S]

/-- **The points of a thickened filling.** -/
theorem mem_thickenedFigure (hΦ : IsThickening o Φ)
    {z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C} :
    z ∈ (R.flatGraph.thickenedFigure Φ).1 ↔ z ∈ L.middlePoints Φ A ∨
      ∃ t, z ∈ L.sitePoints Φ t (R.data t) (Ioo (-(3 / 2)) (5 / 2)) := by
  have hline : ∀ (p : R.Piece), ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun v => L.site p.1 (R.pieceX p, v) :=
    fun p => (L.site_smooth p.1).comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hpiece : ∀ (p : R.Piece) (s : ℝ), s ∈ R.span p →
      R.time p s ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) →
        curveClass Φ (R.curveOf (R.strandOf p)) s A =
          curveClass Φ (fun v => L.site p.1 (R.pieceX p, v)) (R.time p s) A := fun p s hp hu =>
    (curveClass_congr ((R.curveOf_strandOf hp).2 hu) A).trans (curveClass_comp hΦ.1 (hline p)
      ((R.time_facts p).1.differentiable (by simp) s).hasDerivAt ((R.time_facts p).2 s) A)
  constructor
  · rintro ⟨ρ, s, hs, hz⟩
    replace hz : z ∈ curveClass Φ (R.curveOf (R.strandNo.symm ρ)) s A := hz
    rcases R.point_cases (R.strandNo.symm ρ) hs with ⟨e, he, hm⟩ | ⟨p, hp, hsp, hu⟩
    · refine Or.inl ⟨e, s, hm, ?_⟩
      rw [he, show R.curveOf (.inl e) = R.edgeCurve e from rfl,
        curveClass_congr (R.eventually_edgeCurve_core hm)] at hz
      exact hz
    · rw [← hp, hpiece p s hsp hu] at hz
      exact Or.inr ⟨p.1, p.2, _, (R.time_mem hsp).2.1, hu, hz⟩
  · have put : ∀ (σ : R.Strand) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        z ∈ curveClass Φ (R.curveOf σ) s A → z ∈ (R.flatGraph.thickenedFigure Φ).1 := by
      intro σ s hs hz
      rw [← R.strandNo.symm_apply_apply σ] at hz
      exact ⟨R.strandNo σ, s, hs, hz⟩
    rintro (⟨e, s, hs, hz⟩ | ⟨t, r, u, hu, hu', hz⟩)
    · refine put (.inl e) s ⟨(L.window_mem e false).1.le.trans hs.1,
        hs.2.trans (L.window_mem e true).2.le⟩ ?_
      rwa [show R.curveOf (.inl e) = R.edgeCurve e from rfl,
        curveClass_congr (R.eventually_edgeCurve_core hs)]
    · obtain ⟨s, hs, rfl⟩ := R.exists_time ⟨t, r⟩ hu (Ioo_subset_Icc_self hu')
      refine put (R.strandOf ⟨t, r⟩) s (R.time_mem hs).1 ?_
      rw [hpiece _ s hs hu']
      exact hz

omit [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
/-- The rectangles of a thickened filling. -/
theorem mem_coupons_thickenedFigure {w : (unitSquare → X) × Arrow C} :
    w ∈ (R.flatGraph.thickenedFigure Φ).2 ↔ ∃ t, w ∈ L.siteCoupons Φ t (R.data t) := by
  constructor
  · rintro ⟨c, hc, hsame⟩
    exact ⟨_, (R.blockNo.symm c).2, hc.trans (R.coupon_flatGraph c), hsame⟩
  · rintro ⟨t, d, hd, hsame⟩
    refine ⟨R.blockNo ⟨t, d⟩, hd.trans ?_, ?_⟩
    · rw [R.coupon_flatGraph, Equiv.symm_apply_apply]
    · show IsSameCoupon (fun q : unitSquare =>
        Φ (R.blockSquare (R.blockNo.symm (R.blockNo ⟨t, d⟩)) q, 0)) w.1
      rw [Equiv.symm_apply_apply]
      exact hsame

/-- The figure away from one column. -/
def restFigure (Φ : F.carrier × ℝ → X) (t₀ : S) : BordismFigure C X :=
  (L.middlePoints Φ A ∪ L.farPoints Φ t₀ A ∪
      {z | ∃ t, t ≠ t₀ ∧ z ∈ L.sitePoints Φ t (R.data t) (Ioo (-(3 / 2)) (5 / 2))},
    {w | ∃ t, t ≠ t₀ ∧ w ∈ L.siteCoupons Φ t (R.data t)})

/-- **A thickened filling is the column of one site and the rest.** -/
theorem thickenedFigure_eq (hΦ : IsThickening o Φ) (t₀ : S)
    (hw : (R.data t₀).sketch.IsWindow 0 1) (hlo : (R.data t₀).sketch.IsStill (-1) 0)
    (hhi : (R.data t₀).sketch.IsStill 1 2) :
    R.flatGraph.thickenedFigure Φ = R.restFigure Φ t₀ ⊔ Figure.image (𝓡∂ (2 + 1))
      (L.siteChart Φ t₀) (drawingColumn ((R.data t₀).sketch.row 0 hw.low)
        ((R.data t₀).sketch.row 1 hw.high) ((R.data t₀).sketch.diagram hw).figure) := by
  set T := R.data t₀
  have hcol : ∀ z, z ∈ (Figure.image (𝓡∂ (2 + 1)) (L.siteChart Φ t₀) (drawingColumn
      (T.sketch.row 0 hw.low) (T.sketch.row 1 hw.high) (T.sketch.diagram hw).figure)).1 ↔
      z ∈ L.sitePoints Φ t₀ T (Ioo (-1) 2) := by
    intro z
    have hlo' : T.sketch.IsStill (0 - (1 - 0)) 0 := by norm_num; exact hlo
    have hhi' : T.sketch.IsStill 1 (1 + (1 - 0)) := by norm_num; exact hhi
    have hp : ∀ r u, T.sketch.cubePoint 0 1 r u = (1 / 2, T.place r, u) ∧
        T.sketch.cubeSpeed 0 1 r u = (0, 0, 1) := fun r u =>
      ⟨by simp [DefectTQFT.FRS.GraphSketch.cubePoint],
        by simp [DefectTQFT.FRS.GraphSketch.cubeSpeed]⟩
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨-, r, u, hu, hu', hc⟩ :=
        (DefectTQFT.FRS.GraphSketch.mem_drawingColumn_diagram hw hlo' hhi').1 hy
      rw [(hp r u).1, (hp r u).2] at hc
      exact ⟨r, u, hu, ⟨by linarith [hu'.1], by linarith [hu'.2]⟩,
        (L.image_figureClass hΦ t₀ (T.place r) u).subset ⟨y, hc, rfl⟩⟩
    · rintro ⟨r, u, hu, hu', hz⟩
      obtain ⟨y, hy, rfl⟩ := (L.image_figureClass hΦ t₀ (T.place r) u).superset hz
      refine ⟨y, (DefectTQFT.FRS.GraphSketch.mem_drawingColumn_diagram hw hlo' hhi').2
        ⟨?_, r, u, hu, ⟨by linarith [hu'.1], by linarith [hu'.2]⟩, ?_⟩, rfl⟩
      · obtain ⟨a, -, b, -, c, rfl⟩ := hy
        exact ⟨⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self (T.place_mem r)⟩, hu'⟩
      · rw [(hp r u).1, (hp r u).2]
        exact hy
  have hends : ∀ z, z ∈ L.sitePoints Φ t₀ T (Ioo (-(3 / 2)) (5 / 2)) ↔
      z ∈ L.sitePoints Φ t₀ T (Ioo (-1) 2) ∨ z ∈ L.farPoints Φ t₀ A := by
    intro z
    constructor
    · rintro ⟨r, u, hu, hu', hz⟩
      by_cases h : u ∈ Ioo (-1 : ℝ) 2
      · exact Or.inl ⟨r, u, hu, h, hz⟩
      rcases R.piece_cases ⟨t₀, r⟩ with ⟨e, b, he⟩ | ⟨q, hq⟩
      · obtain ⟨rfl, hr⟩ := Sigma.mk.inj_iff.1 he
        obtain rfl := eq_of_heq hr
        refine Or.inr ⟨e, b, rfl, u, ?_, ?_⟩
        · have hl := R.levels_line e b
          simp only [mem_Ioo, not_and_or, not_lt] at h
          cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hl ⊢
          · exact ⟨h.resolve_left (by linarith [hu.1, hl.1.1]), hu'.2⟩
          · exact ⟨hu'.1, h.resolve_right (by linarith [hu.2, hl.2.2])⟩
        · rwa [← R.place_line e b]
      · obtain ⟨h1, h2⟩ := R.levels_inner q.1 q.2
        rw [← hq] at h1 h2
        exact absurd ⟨by linarith [hu.1, h1.1], by linarith [hu.2, h2.2]⟩ h
    · rintro (⟨r, u, hu, hu', hz⟩ | ⟨e, b, rfl, u, hu, hz⟩)
      · exact ⟨r, u, hu, ⟨by linarith [hu'.1], by linarith [hu'.2]⟩, hz⟩
      · rw [← R.place_line e b] at hz
        have hl := R.levels_line e b
        refine ⟨R.line e b, u, ?_, ?_, hz⟩ <;>
          cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hu hl ⊢
        · exact ⟨by linarith [hu.1, hl.1.2], by linarith [hu.2, hl.2]⟩
        · exact ⟨by linarith [hu.1, hl.1], by linarith [hu.2, hl.2.1]⟩
        · exact ⟨by linarith [hu.1], hu.2⟩
        · exact ⟨hu.1, by linarith [hu.2]⟩
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · show _ ↔ z ∈ _ ∪ _
    rw [R.mem_thickenedFigure hΦ, mem_union, hcol]
    simp only [restFigure, mem_union, mem_ofPred_eq]
    constructor
    · rintro (h | ⟨t, ht⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · by_cases h : t = t₀
        · subst h
          rcases (hends z).1 ht with h' | h'
          exacts [Or.inr h', Or.inl (Or.inl (Or.inr h'))]
        · exact Or.inl (Or.inr ⟨t, h, ht⟩)
    · rintro (((h | h) | ⟨t, -, ht⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨t₀, (hends z).2 (Or.inr h)⟩
      · exact Or.inr ⟨t, ht⟩
      · exact Or.inr ⟨t₀, (hends z).2 (Or.inl h)⟩
  · show _ ↔ w ∈ _ ∪ _
    rw [R.mem_coupons_thickenedFigure, mem_union]
    have hsq : ∀ (d : T.Coupon), (L.siteChart Φ t₀ ∘
        unitSquare.domRestrict (T.sketch.cubeSquare 0 1 d)) = fun q : unitSquare =>
          Φ (L.site t₀ ((T.rect d).1.1 + ((T.rect d).1.2 - (T.rect d).1.1) * (q : ℝ × ℝ).1,
            (T.rect d).2.1 + ((T.rect d).2.2 - (T.rect d).2.1) * (q : ℝ × ℝ).2), 0) := fun d =>
      funext fun q => by
        simp [siteChart, DefectTQFT.FRS.GraphSketch.cubeSquare, Set.domRestrict]
    constructor
    · rintro ⟨t, ht⟩
      by_cases h : t = t₀
      · subst h
        obtain ⟨d, hd, hsame⟩ := ht
        refine Or.inr ⟨(unitSquare.domRestrict (T.sketch.cubeSquare 0 1 d),
          Arrow.mk (T.morph d)), ?_, hd, ?_⟩
        · rw [DefectTQFT.FRS.GraphSketch.drawingColumn_diagram_snd]
          exact ⟨d, R.rect_mem _ d, rfl⟩
        · rw [hsq]
          exact hsame
      · exact Or.inl ⟨t, h, ht⟩
    · rintro (⟨t, -, ht⟩ | ⟨w₀, hw₀, hd, hsame⟩)
      · exact ⟨t, ht⟩
      · rw [DefectTQFT.FRS.GraphSketch.drawingColumn_diagram_snd] at hw₀
        obtain ⟨d, -, rfl⟩ := hw₀
        rw [hsq] at hsame
        exact ⟨t₀, d, hd, hsame⟩

omit [IsManifold (𝓡∂ (2 + 1)) ∞ X] [RightRigidCategory C] [Finite E] [Finite S] in
/-- The rest is apart from the column. -/
theorem restFigure_apart (hinj : Function.Injective Φ) (t₀ : S) :
    (∀ z ∈ (R.restFigure Φ t₀).1, z.1 ∉ L.siteChart Φ t₀ '' columnSlab) ∧
      ∀ w ∈ (R.restFigure Φ t₀).2, ∀ q, w.1 q ∉ L.siteChart Φ t₀ '' column := by
  constructor
  · rintro z hz ⟨p, ⟨⟨-, hp1⟩, hp2⟩, hpz⟩
    rcases hz with (⟨e, s, hs, a, -, b, -, c, rfl⟩ | ⟨e, b, -, u, hu, a, -, β, -, c, rfl⟩) |
      ⟨t, ht, r, u, -, -, a, -, β, -, c, rfl⟩
    · exact core_ne_piecePoint hs (q := p.2) ⟨hp1, by linarith [hp2.1], by linarith [hp2.2]⟩
        (Prod.mk.inj (hinj hpz)).1.symm
    · have h := (L.site_injective _ _ _ _ (Prod.mk.inj (hinj hpz)).1).2
      rw [h] at hp2
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hu
      · linarith [hu.1, hp2.2]
      · linarith [hu.2, hp2.1]
    · exact ht (L.site_injective _ _ _ _ (Prod.mk.inj (hinj hpz)).1).1.symm
  · rintro w ⟨t, ht, d, -, ρ, hρ, -⟩ q ⟨p, -, hpq⟩
    exact ht (L.site_injective _ _ _ _ (Prod.mk.inj (hinj (hpq.trans (hρ q)))).1).1.symm

end Filling

end LegSystem

/-! ### One map -/

section Map

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
  {S₁ S₂ : DecoratedSurface C} {V : BordismB S₁.surface S₂.surface} {A : C} {E S : Type}
  [Finite E] [Finite S] {L : LegSystem F E S}

include hθ hD in
/-- **Substitution in one site**: fillings which differ in one site by substitutes have graphs
with one map. -/
theorem LegSystem.Filling.map_eq_of_isSubstitute {Φ : F.carrier × ℝ → V.carrier}
    (hΦ : IsThickening V.orientation Φ) (hinj : Function.Injective Φ)
    (hpos : ∀ p, (F.orientation.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)
      ).PreservesAt V.orientation Φ p)
    {R R' : L.Filling A} {t₀ : S} (hsame : ∀ t, t ≠ t₀ → R'.data t = R.data t)
    (hsub : IsSubstitute hθ.1.2 (R.data t₀).sketch (R'.data t₀).sketch)
    {G G' : CobordismGraph V} (hG : G.figure = R.flatGraph.thickenedFigure Φ)
    (hG' : G'.figure = R'.flatGraph.thickenedFigure Φ) (n : ℤ) :
    Z.map ⟨V, G, n⟩ = Z.map ⟨V, G', n⟩ := by
  obtain ⟨d, hd, hval, hcol⟩ := hsub.exists_diagram
  have hrest : R'.restFigure Φ t₀ = R.restFigure Φ t₀ := by
    refine Prod.ext ?_ ?_
    · refine congrArg (L.middlePoints Φ A ∪ L.farPoints Φ t₀ A ∪ ·) (Set.ext fun z => ?_)
      exact exists_congr fun t => and_congr_right fun ht => by rw [hsame t ht]
    · exact Set.ext fun w => exists_congr fun t => and_congr_right fun ht => by rw [hsame t ht]
  obtain ⟨hr₁, hr₂⟩ := R.restFigure_apart hinj t₀
  refine DefectTQFT.RTDefect.map_eq_of_presentedVal_eq Z hθ hD
    ((R.data t₀).sketch.isCentred_row 0 hsub.window.low)
    ((R.data t₀).sketch.isCentred_row 1 hsub.window.high)
    (fun c q _ => plaque_diagram_upright _ hsub.window c q) hd hval
    (L.isSpaceChart_siteChart hΦ.1 hinj hpos t₀) (subset_univ _) hr₁ hr₂ ?_ ?_
  · exact hG.trans (R.thickenedFigure_eq hΦ t₀ hsub.window hsub.still.1 hsub.still.2)
  · rw [hcol, ← hrest]
    exact hG'.trans (R'.thickenedFigure_eq hΦ t₀ hsub.window' hsub.still'.1 hsub.still'.2)

end Map

end FieldTheoryResults.RTDefect

end
