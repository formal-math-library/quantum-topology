/-
Flat ribbon graphs on a surface, placed in the slice of a world sheet.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.DefectTQFT.Proofs.RTDefect.Model
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.Lemmas.DefectTQFT.RTDefect.FlatGraph.Graph

/-!
# Flat graphs in the slice of a world sheet

A diffeomorphism of an oriented closed surface onto a world sheet makes a flat graph on the surface
a network in the slice, which through a bicollar of the sheet agrees with the ribbon graph of the
thickened surface.

## Main definitions

* `FieldTheoryResults.RTDefect.FlatGraph.toNetwork`: the network in the slice.

## Main results

* `FieldTheoryResults.RTDefect.FlatGraph.placedFigure_toNetwork`: placed by a bicollar, the network shows
  the thickened figure.
-/

open Set Filter Topology CategoryTheory MonoidalCategory DefectTQFT.RTDefect DGGPR
open RibbonGraphB (level outward unitSquare IsSameCoupon)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

/-- A map of the plane which preserves the orientation of a surface with boundary makes its two
partial derivatives a positive pair. -/
theorem isPositivePair_of_preservesAt {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
    {o : Manifold.Orientation (𝓡∂ 2) X} {f : ℝ × ℝ → X} {q : ℝ × ℝ}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt o f q) :
    DefectTQFT.FRS.IsPositivePair o (f q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f q ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f q ((0 : ℝ), (1 : ℝ))) := by
  obtain ⟨L, hL, hLo⟩ := h
  set b₀ : Module.Basis (Fin (Module.finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
    (Module.Basis.finTwoProd ℝ).reindex
      (finCongr (by simp [Module.finrank_prod] : 2 = Module.finrank ℝ (ℝ × ℝ)))
  refine ⟨(b₀.map L).reindex (finCongr L.finrank_eq), fun i => ?_, ?_⟩
  · rw [Module.Basis.reindex_apply, Module.Basis.map_apply, hL]
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast finrank_euclideanSpace_fin.symm j = i :=
      ⟨Fin.cast finrank_euclideanSpace_fin i, Fin.ext rfl⟩
    have e : ∀ n : Fin (Module.finrank ℝ (ℝ × ℝ)), n.val = j.val →
        b₀ n = ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] j := fun n hn => by
      refine ((Module.Basis.reindex_apply _ _ _).trans
        (congrArg (Module.Basis.finTwoProd ℝ) (Fin.ext hn : _ = j))).trans ?_
      fin_cases j <;> simp
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f q) (e _ rfl)).trans ?_
    fin_cases j <;> rfl
  · rw [Module.Basis.orientation_reindex, Module.Basis.orientation_map]
    exact hLo

namespace FlatGraph

variable {F : BordismB.ClosedOrientedManifold 2} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C]

section Sheet

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] {A : C} [FrobeniusObj A]
  {X : DefectTQFT.FRS.WorldSheet k A} (e : F.carrier ≃ₘ⟮𝓡 2, 𝓡∂ 2⟯ X.carrier)

omit [RightRigidCategory C] in
/-- Points of an image of a closed surface are inside. -/
theorem apply_mem_interior (x : F.carrier) : e x ∈ (𝓡∂ 2).interior X.carrier :=
  (e.mdifferentiable (by simp) x).isInteriorPoint_of_surjective_mfderiv
    ((e.mfderivToContinuousLinearEquiv (by simp) x).surjective) BoundarylessManifold.isInteriorPoint

omit [RightRigidCategory C] in
/-- The velocity of a curve in the slice. -/
theorem curveVelocity_slice {γ : ℝ → F.carrier} (hγ : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    DefectTQFT.FRS.curveVelocity (fun u => (e (γ u), (0 : ℝ))) s =
      (mfderiv (𝓡 2) (𝓡∂ 2) e (γ s) (mfderiv 𝓘(ℝ) (𝓡 2) γ s (1 : ℝ)), 0) := by
  have h := ((e.mdifferentiable (by simp) (γ s)).hasMFDerivAt.comp s
    (hγ.mdifferentiableAt (by simp)).hasMFDerivAt).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) s)
  exact DFunLike.congr_fun (h.hasMFDerivWithinAt.mfderivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt) (1 : ℝ)

omit [RightRigidCategory C] in
/-- The derivative of a square in the sheet. -/
theorem squareDeriv_sheet {κ : ℝ × ℝ → F.carrier} (hκ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    DefectTQFT.FRS.squareDeriv (e ∘ κ) q v =
      mfderiv (𝓡 2) (𝓡∂ 2) e (κ q) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q v) := by
  have h := (e.mdifferentiable (by simp) (κ q)).hasMFDerivAt.comp q
    (hκ.mdifferentiableAt (by simp)).hasMFDerivAt
  exact DFunLike.congr_fun (h.hasMFDerivWithinAt.mfderivWithin
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one) q hq).uniqueMDiffWithinAt) v

omit [RightRigidCategory C] in
/-- The vertical framing along a smooth curve in the slice is continuous. -/
theorem continuous_verticalFraming {γ : ℝ → F.carrier} (hγ : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ) :
    Continuous fun s => (⟨(e (γ s), (0 : ℝ)), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ)) := by
  set Ψ : ℝ × ℝ → X.carrier × ℝ := fun q => (e (γ q.1), q.2) with hΨ
  have hΨs : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ :=
    ((e.contMDiff.comp hγ).comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff
  have hin : Continuous fun s : ℝ =>
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm ((s, 0), ((0 : ℝ), (1 : ℝ))) :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  refine ((hΨs.contMDiff_tangentMap (m := ∞) le_rfl).continuous.comp hin).congr fun s => ?_
  have h := ((hΨs.mdifferentiableAt (x := (s, (0 : ℝ))) (by simp)).hasMFDerivAt.comp (0 : ℝ)
    (((hasFDerivAt_const s (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))).hasMFDerivAt)).mfderiv
  have h' := (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡∂ 2) (e (γ s)) (0 : ℝ)).prodMk
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ))
  rw [show Ψ ∘ Prod.mk s = fun t => (e (γ s), id t) from rfl, h'.mfderiv] at h
  exact (congrArg (fun v => (⟨(e (γ s), (0 : ℝ)), v⟩ :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (DFunLike.congr_fun h (1 : ℝ))).symm

variable (he : ∀ x, F.orientation.PreservesAt X.orientation e x)

include he in
/-- Squares carried to a world sheet are positive. -/
theorem square_positive_sheet (P : FlatGraph F C) (c : Fin P.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    DefectTQFT.FRS.IsPositivePair X.orientation (e (P.square c q))
      (DefectTQFT.FRS.squareDeriv (e ∘ P.square c) q ((1 : ℝ), (0 : ℝ)))
      (DefectTQFT.FRS.squareDeriv (e ∘ P.square c) q ((0 : ℝ), (1 : ℝ))) := by
  have hκ := (P.square_smooth c).mdifferentiableAt (x := q) (by simp)
  have h := isPositivePair_of_preservesAt
    ((he _).comp (P.square_positive c q hq) (e.mdifferentiable (by simp) _) hκ)
  rw [squareDeriv_sheet e (P.square_smooth c) hq, squareDeriv_sheet e (P.square_smooth c) hq]
  rw [mfderiv_comp q (e.mdifferentiable (by simp) _) hκ] at h
  exact h

/-- **The network of a flat graph** in the slice of a world sheet. -/
def toNetwork (P : FlatGraph F C) (kind : Fin P.graph.coupons → DefectTQFT.FRS.CouponKind X) :
    DefectTQFT.FRS.Network X where
  graph := P.graph
  colouring := P.colouring
  kind := kind
  strand r s := (e (P.curve r s), 0)
  framing _ _ := (0, 1)
  plaque c := e ∘ P.square c
  dir_eq := P.dir_eq
  annular_eq := P.annular_eq
  strand_contMDiffOn r := ((e.contMDiff.comp (P.curve_smooth r)).prodMk contMDiff_const).contMDiffOn
  framing_continuousOn r := (continuous_verticalFraming e (P.curve_smooth r)).continuousOn
  framing_independent r s hs := by
    rw [curveVelocity_slice e (P.curve_smooth r) hs]
    refine LinearIndependent.pair_iff.2 fun a b h => ?_
    have key : ∀ u : EuclideanSpace ℝ (Fin 2),
        a • (u, (0 : ℝ)) + b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = 0 →
          a • u = 0 ∧ b = 0 := fun u hu =>
      ⟨by simpa using congrArg Prod.fst hu, by simpa using congrArg Prod.snd hu⟩
    obtain ⟨h1, h2⟩ := key _ h
    refine ⟨(smul_eq_zero.1 h1).resolve_right fun h0 => P.curve_regular r s hs ?_, h2⟩
    exact (e.mfderivToContinuousLinearEquiv (by simp) (P.curve r s)).injective
      (h0.trans (map_zero (e.mfderivToContinuousLinearEquiv (by simp) (P.curve r s))).symm)
  plaque_contMDiffOn c := (e.contMDiff.comp (P.square_smooth c)).contMDiffOn
  plaque_interior c q _ := apply_mem_interior e _
  plaque_positive c _ hq := square_positive_sheet e he P c hq
  plaque_injective c c' q hq q' hq' h := P.square_injective c c' q hq q' hq' (e.injective h)
  strand_injective r r' s hs s' hs' h :=
    P.curve_injective r r' s hs s' hs' (e.injective (congrArg Prod.fst h))
  strand_plaque r c s hs q hq h :=
    P.curve_square r c s hs q hq (e.injective (congrArg Prod.fst h))
  legs_attached c top := by
    obtain ⟨xs, hsort, hxs, hall⟩ := P.legs_attached c top
    refine ⟨xs, hsort, hxs, List.forall₂_iff_get.2 ⟨hall.length_eq, fun i h h' => ?_⟩⟩
    obtain ⟨hb, hpt, a, β, hβ, hv⟩ := hall.get h h'
    have hx := hxs _ (List.get_mem xs ⟨i, h'⟩)
    generalize (P.graph.legs c top).get ⟨i, h⟩ = p at hb hpt hv
    set x := xs.get ⟨i, h'⟩
    obtain ⟨r, b⟩ := p
    dsimp only at hb
    subst hb
    have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self hx, level_mem top⟩
    refine ⟨congrArg (fun y => (e y, (0 : ℝ))) hpt, ⟨-outward (!top) * a, β, hβ, ?_⟩, rfl⟩
    rw [curveVelocity_slice e (P.curve_smooth r) (level_mem _),
      squareDeriv_sheet e (P.square_smooth c) hq, squareDeriv_sheet e (P.square_smooth c) hq]
    have hlin : ∀ L L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        L = L' → ∀ U V W : EuclideanSpace ℝ (Fin 2), W = a • U + β • V →
          (-outward (!top)) • (L W, (0 : ℝ)) =
            ((-outward (!top) * a) • L' U + (β * outward top) • L' V, (0 : ℝ)) := by
      rintro L _ rfl U V W rfl
      refine Prod.ext ?_ (by simp)
      have hβb : β * outward top = -outward (!top) * β := by cases top <;> simp [outward]
      simp only [Prod.smul_fst, map_add, map_smul, smul_add, smul_smul, hβb]
    exact hlin _ _ (congrArg (fun y =>
      (mfderiv (𝓡 2) (𝓡∂ 2) e y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) hpt)
      _ _ _ hv

end Sheet

section Placed

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] {A : C} [FrobeniusObj A]
  {X : DefectTQFT.FRS.WorldSheet k A} {e : F.carrier ≃ₘ⟮𝓡 2, 𝓡∂ 2⟯ X.carrier}
  {U U' : BordismB.ClosedOrientedManifold 2} {V : BordismB U U'}
  {band : X.carrier × ℝ → V.carrier}

omit [RightRigidCategory C] in
/-- A bicollar of a sheet thickens the surface. -/
theorem isThickening_band (he : ∀ x, F.orientation.PreservesAt X.orientation e x)
    (hb : IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ band)
    (hbo : (X.orientation.prod DefectTQFT.FRS.realLine).Preserves V.orientation band)
    (hbi : Function.Injective band) :
    IsThickening V.orientation (fun p : F.carrier × ℝ => band (e p.1, p.2)) := by
  have hm : ∀ p : F.carrier × ℝ, MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ))
      (Prod.map e id) p := fun p =>
    (e.mdifferentiable (by simp) p.1).prodMap mdifferentiableAt_id
  refine ⟨hb.contMDiff.comp ((e.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun x y h => e.injective (congrArg Prod.fst (hbi h)), fun x => ?_⟩
  exact (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hbo _).comp
    ((he x).prodMap (Manifold.Orientation.preservesAt_id _ _) (e.mdifferentiable (by simp) x)
      mdifferentiableAt_id) (hb.mdifferentiable (by simp) _) (hm (x, 0))

/-- **Placed by a bicollar, the network of a flat graph shows the thickened figure.** -/
theorem placedFigure_toNetwork (P : FlatGraph F C)
    (he : ∀ x, F.orientation.PreservesAt X.orientation e x)
    (kind : Fin P.graph.coupons → DefectTQFT.FRS.CouponKind X) {h : X.carrier → ℝ}
    (hpos : ∀ x, 0 < h x) (hb : IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ band) :
    placedFigure band h (P.toNetwork e he kind) =
      P.thickenedFigure fun p : F.carrier × ℝ => band (e p.1, p.2) := by
  have hvel : ∀ (r : Fin P.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) band (e (P.curve r s), 0)
          (DefectTQFT.FRS.curveVelocity (fun u => (e (P.curve r u), (0 : ℝ))) s) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => band (e (P.curve r u), 0)) s (1 : ℝ) := by
    intro r s hs
    rw [curveVelocity_slice e (P.curve_smooth r) hs]
    have h := (hb.mdifferentiable (by simp) (e (P.curve r s), (0 : ℝ))).hasMFDerivAt.comp s
      (((e.mdifferentiable (by simp) (P.curve r s)).hasMFDerivAt.comp s
        ((P.curve_smooth r).mdifferentiableAt (by simp)).hasMFDerivAt).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) s))
    exact (DFunLike.congr_fun h.mfderiv (1 : ℝ)).symm
  have hfib : ∀ x : F.carrier,
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) band (e x, 0)
          ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => band (e x, t)) 0 (1 : ℝ) := fun x => by
    have h := (hb.mdifferentiable (by simp) (e x, (0 : ℝ))).hasMFDerivAt.comp (0 : ℝ)
      ((hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡∂ 2) (e x) (0 : ℝ)).prodMk
        (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ)))
    exact (DFunLike.congr_fun h.mfderiv (1 : ℝ)).symm
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨r, s, hs, -, a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨r, s, hs, a, ha, b, hb, c, Sigma.ext rfl (heq_of_eq ?_)⟩
    exact Prod.ext ((map_smul _ _ _).trans (congrArg (a • ·) (hvel r s hs)))
      (Prod.ext ((map_add _ _ _).trans (congrArg₂ (· + ·)
        ((map_smul _ _ _).trans (congrArg (b • ·) (hfib _)))
        ((map_smul _ _ _).trans (congrArg (c • ·) (hvel r s hs))))) rfl)
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨r, s, hs, by simpa [toNetwork] using hpos _, a, ha, b, hb, c, rfl⟩,
      Sigma.ext rfl (heq_of_eq ?_)⟩
    exact Prod.ext ((map_smul _ _ _).trans (congrArg (a • ·) (hvel r s hs)))
      (Prod.ext ((map_add _ _ _).trans (congrArg₂ (· + ·)
        ((map_smul _ _ _).trans (congrArg (b • ·) (hfib _)))
        ((map_smul _ _ _).trans (congrArg (c • ·) (hvel r s hs))))) rfl)
  · rintro ⟨w₀, ⟨c, hc, hsame⟩, rfl⟩
    exact ⟨c, hc, hsame.comp_left band⟩
  · rintro ⟨c, hc, ρ, hρ, hρb⟩
    exact ⟨(fun q => (e (P.square c (ρ q : ℝ × ℝ)), (0 : ℝ)), w.2),
      ⟨c, hc, ρ, fun q => rfl, hρb⟩, Prod.ext (funext fun q => (hρ q).symm) rfl⟩

end Placed

end FlatGraph

end FieldTheoryResults.RTDefect

end
