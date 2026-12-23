import Canon.DGGPR.StateSpace.Proofs.Bound.CouponBallLegs
import Canon.DGGPR.Proofs.Spanning.Setting
import Canon.Lyubashenko.RenormalizedInvariant.Proofs

/-!
# The value of a capped filling in the colour of its coupon

A filling of the sphere with a row is closed by the ball with one coupon.  If the colours of a set
`𝒢` meet no coupon of the filling and one of them is in the row, the value of the closed cobordism
is linear in the colour of the coupon and does not change when this colour is composed with
automorphisms of the colours in `𝒢`.

## Main definitions

* `FieldTheoryResults.DGGPR.rowEndsMap`: the automorphism of the object of a row given by automorphisms of
  the colours.

## Main results

* `FieldTheoryResults.DGGPR.exists_linearMap_value_capBall`: linearity and invariance.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory Set RibbonGraphB BordismB TopologicalSpace
open _root_.DGGPR _root_.DGGPR.Spanning _root_.DGGPR.Universal _root_.DGGPR.ClosedInvariant
open DefectTQFT.RT Lyubashenko.Contraction Lyubashenko.Bichrome
open Canon (endsObjectMapIso)

noncomputable section

namespace FieldTheoryResults.DGGPR

universe v u

section Figures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The automorphism of the object of a row given by automorphisms of the colours. -/
def rowEndsMap (e : ∀ x : C, x ≅ x) (row : List (C × Bool)) : rowObj row ≅ rowObj row :=
  rowIso row ≪≫ endsObjectMapIso e (row : List (Canon.TangleEnd C)) ≪≫ (rowIso row).symm

/-- The colour of a coupon with the row at its bottom and nothing at its top as a box. -/
theorem couponBox_eq_castBox {A B : Boundary C} (D : Diagram A B) (c : Fin D.graph.coupons)
    {g : D.graph.baseColour D.colouring.ribbon c false ⟶
      D.graph.baseColour D.colouring.ribbon c true}
    {row : List (C × Bool)} (hs : D.ends c false = row) (ht : D.ends c true = [])
    {y : rowObj row ⟶ 𝟙_ C} (h : Arrow.mk g = Arrow.mk y) :
    couponBox D c g = castBox hs.symm ht.symm ((rowIso row).inv ≫ y) := by
  obtain ⟨h₁, h₂, rfl⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  subst hs
  have h' : ∀ {s t : List (Canon.TangleEnd C)} (ht : t = [])
      (X Y : C) (a : RibbonSkein.OtherBridge.lineObj s = X)
      (b : RibbonSkein.OtherBridge.lineObj t = Y) (a' : X = rowObj s) (b' : 𝟙_ C = Y)
      (y : rowObj s ⟶ 𝟙_ C),
      (RibbonSkein.OtherBridge.lineObjIso s).inv ≫ eqToHom a ≫
        (eqToHom a' ≫ y ≫ eqToHom b') ≫ eqToHom b.symm ≫
          (RibbonSkein.OtherBridge.lineObjIso t).hom =
        castBox rfl ht.symm ((rowIso s).inv ≫ y) := by
    intro s t ht X Y a b a' b' y
    subst ht a b'
    simp [castBox, rowIso, RibbonSkein.OtherBridge.lineObjIso]
    erw [Category.comp_id]
    exact congrArg (eqToHom a' ≫ ·) (Category.comp_id y)
  exact h' ht _ _ (D.lineObj_ends c false) (D.lineObj_ends c true) h₁ h₂.symm y

theorem endsObjectMapIso_castBox (e : ∀ x : C, x ≅ x)
    {s t s' t' : List (Canon.TangleEnd C)} (hs : s = s') (ht : t = t') (f : Box C s t) :
    (endsObjectMapIso e s').inv ≫ castBox hs ht f ≫ (endsObjectMapIso e t').hom =
      castBox hs ht ((endsObjectMapIso e s).inv ≫ f ≫ (endsObjectMapIso e t).hom) := by
  subst hs ht
  simp [castBox]

/-- The colour of the coupon of the ball. -/
theorem capBall_eq_cobordismWithCoupon (M : CGP.UnitBall.Model) {row : List (C × Bool)}
    (hrow : row ≠ []) (y y' : rowObj row ⟶ 𝟙_ C) :
    capBall M row hrow y' = cobordismWithCoupon (capBall M row hrow y) (0 : Fin 1)
      ((legColouring row false y').coupon (0 : Fin 1)) := by
  have h : (legColouring row false y').coupon =
      Function.update (legColouring row false y).coupon (0 : Fin 1)
        ((legColouring row false y').coupon (0 : Fin 1)) := by
    funext c
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
    exact (Function.update_self (0 : Fin 1) ((legColouring row false y').coupon (0 : Fin 1))
      (legColouring row false y).coupon).symm
  unfold cobordismWithCoupon graphWithCoupon withCoupon capBall capGraph legDrawing
  dsimp only
  rw [← h]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Recolouring commutes with an injective map. -/
theorem image_comp_recolourSquare {X Y : Type*} {j : X → Y} {K : Set X} {g : Arrow C}
    {S : Set ((unitSquare → X) × Arrow C)} (hj : ∀ z ∈ S, j '' range z.1 = j '' K → range z.1 = K) :
    (fun w : (unitSquare → X) × Arrow C => (j ∘ w.1, w.2)) '' (recolourSquare K g '' S) =
      recolourSquare (j '' K) g ''
        ((fun w : (unitSquare → X) × Arrow C => (j ∘ w.1, w.2)) '' S) := by
  rw [image_image, image_image]
  exact image_congr fun z hz => (recolourSquare_map j g (hj z hz)).symm

/-- The coupons in a part of a graph with a recoloured coupon. -/
theorem part_snd_graphWithCoupon {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (T : CobordismGraph W) (c : Fin T.diagram.graph.coupons)
    (f : T.diagram.graph.baseColour T.diagram.colouring.ribbon c false ⟶
      T.diagram.graph.baseColour T.diagram.colouring.ribbon c true) (U : Set W.carrier) :
    ((graphWithCoupon T c f).figure.part U).2 =
      recolourSquare (couponImage T c) (Arrow.mk f) '' (T.figure.part U).2 := by
  refine Subset.antisymm ?_ ?_
  · rintro w ⟨hw, hwU⟩
    obtain ⟨w₀, hw₀, rfl⟩ := (figure_snd_graphWithCoupon T c f).subset hw
    exact ⟨w₀, ⟨hw₀, fun q => by simpa [recolourSquare_fst] using hwU q⟩, rfl⟩
  · rintro _ ⟨w₀, ⟨hw₀, hwU⟩, rfl⟩
    exact ⟨(figure_snd_graphWithCoupon T c f).superset (mem_image_of_mem _ hw₀),
      fun q => by simpa [recolourSquare_fst] using hwU q⟩

/-- A part without the coupon does not see its colour. -/
theorem part_graphWithCoupon_of_disjoint {S S' : DecoratedSurface C}
    {W : BordismB S.surface S'.surface} (T : CobordismGraph W) (c : Fin T.diagram.graph.coupons)
    (f : T.diagram.graph.baseColour T.diagram.colouring.ribbon c false ⟶
      T.diagram.graph.baseColour T.diagram.colouring.ribbon c true) {U : Set W.carrier}
    (h : Disjoint (couponImage T c) U) :
    (graphWithCoupon T c f).figure.part U = T.figure.part U := by
  refine Prod.ext ?_ ?_
  · show {z ∈ (graphWithCoupon T c f).figure.1 | _} = _
    rw [figure_fst_graphWithCoupon]
    rfl
  · refine (part_snd_graphWithCoupon T c f U).trans (recolourSquare_image_eq_self _
      fun w hw e => ?_)
    obtain ⟨x, hx, -⟩ := exists_mem_couponImage T c
    obtain ⟨q, rfl⟩ := e.superset hx
    exact disjoint_left.1 h hx (hw.2 q)

/-- A graph carried by a diffeomorphism and back. -/
theorem mapDiffeomorph_symm_cancel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
    (T : InManifold C o) (a : M ≃ₘ^∞⟮I, I'⟯ M') (ha : o.Preserves o' a)
    (b : M' ≃ₘ^∞⟮I', I⟯ M) (hb : o'.Preserves o b) (h : ∀ x, b (a x) = x) :
    (T.mapDiffeomorph a ha).mapDiffeomorph b hb = T := by
  have hd : (b ∘ a : M → M) = id := funext h
  refine InManifold.ext_figure (Prod.ext ?_ ?_)
  · show _ '' (_ '' T.strands) = T.strands
    rw [image_image]
    refine (image_congr fun z _ => ?_).trans (image_id' _)
    have e : (mfderiv I' I b (a z.1)).comp (mfderiv I I' a z.1) =
        ContinuousLinearMap.id ℝ (TangentSpace I z.1) := by
      rw [← mfderiv_comp z.1 (b.mdifferentiable (by simp) _) (a.mdifferentiable (by simp) _), hd]
      exact mfderiv_id
    refine Sigma.ext (h z.1) (heq_of_eq ?_)
    exact Prod.ext (DFunLike.congr_fun e z.2.1) (Prod.ext (DFunLike.congr_fun e z.2.2.1) rfl)
  · show _ '' (_ '' T.coupons) = T.coupons
    rw [image_image]
    refine (image_congr fun z _ => ?_).trans (image_id' _)
    exact Prod.ext (funext fun q => h (z.1 q)) rfl

end Figures

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i}
  {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  {dp dm D : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- The statement for a finite family of colours. -/
theorem exists_linearMap_value_capBall_family (hC : TensorCat.IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hθ : TensorCat.IsRibbon θ)
    (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
    (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε)
    {θF : F ≅ F} (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hΛ : Λ ≠ 0) (hΛi : TensorCat.IsTwoSidedIntegral m ε Λ)
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (hd : dp * dm ≠ 0) (hD : D ^ 2 = dp * dm)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (M : CGP.UnitBall.Model) {row : List (C × Bool)} (hrow : row ≠ [])
    (hP : ∃ a ∈ row, Projective a.1)
    (Wm : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) (rowSphere row))
    (hWm : Wm.IsAdmissible) {𝒢 : Set C} (hW : AvoidsAtCoupons 𝒢 Wm) (hF𝒢 : F ∉ 𝒢)
    (h𝒢 : ∃ a ∈ row, a.1 ∈ 𝒢) {n : ℕ} (y : Fin n → (rowObj row ⟶ 𝟙_ C)) :
    ∃ φ : (rowObj row ⟶ 𝟙_ C) →ₗ[k] k,
      (∀ a, value hZ.congr ((Cob.homMk (L := cobordismLaws C) (S := 𝟙_ _)
          (T := ⟨rowSphere row⟩) Wm hWm) ≫
        Cob.homMk (S := ⟨rowSphere row⟩) (T := 𝟙_ _) (capBall M row hrow (y a))
          (isAdmissible_capBall M row hrow (y a))) = φ (y a)) ∧
      ∀ e : ∀ x : C, x ≅ x, (∀ x ∉ 𝒢, e x = Iso.refl x) →
        ∀ f : rowObj row ⟶ 𝟙_ C, φ ((rowEndsMap e row).inv ≫ f) = φ f := by
  classical
  let B := capBall M row hrow 0
  obtain ⟨X, hV⟩ := DecoratedCobordism.exists_isGluing Wm B
  obtain ⟨j₁, j₂, hg, hs, h1', h2, β, hβ, hw⟩ := hV
  -- the coupon in the closed cobordism
  obtain ⟨z₀, hz₀, hz₀a, hz₀r⟩ := exists_mem_figure_snd B.graph (0 : Fin 1)
  obtain ⟨cV, harrV, himg⟩ := exists_coupon_of_mem X.graph (z := (j₂ ∘ z₀.1, z₀.2))
    (h2.superset (Or.inr ⟨z₀, hz₀, rfl⟩))
  let g : Fin n → (B.graph.diagram.graph.baseColour B.graph.diagram.colouring.ribbon (0 : Fin 1)
      false ⟶ B.graph.diagram.graph.baseColour B.graph.diagram.colouring.ribbon (0 : Fin 1)
        true) := fun a => (legColouring row false (y a)).coupon (0 : Fin 1)
  obtain ⟨fV, hfV, -⟩ := exists_castFamily (k := k) (harrV.trans hz₀a) g
  rw [range_comp, hz₀r] at himg
  have hgl : ∀ a, Wm.IsGluing (capBall M row hrow (y a))
      (cobordismWithCoupon X cV (fV a)) := by
    intro a
    rw [capBall_eq_cobordismWithCoupon M hrow 0 (y a)]
    refine ⟨j₁, j₂, hg, hs, ?_, ?_, β, hβ, hw⟩
    · show {z ∈ (graphWithCoupon X.graph cV (fV a)).figure.1 | _} = _ ∪ _
      rw [figure_fst_graphWithCoupon]
      refine h1'.trans (congrArg (_ ∪ ·) ?_)
      exact congrArg (Set.image _) (figure_fst_graphWithCoupon B.graph (0 : Fin 1) (g a)).symm
    · show (graphWithCoupon X.graph cV (fV a)).figure.2 = _ ∪ _
      rw [figure_snd_graphWithCoupon, himg, hfV a, h2, image_union]
      refine congrArg₂ (· ∪ ·) (recolourSquare_image_eq_self _ ?_) (map_snd_recolourSquare
        hg.injective_right _ _ (figure_snd_graphWithCoupon B.graph (0 : Fin 1) (g a))).symm
      rintro _ ⟨w, -, rfl⟩ e
      obtain ⟨q, hq⟩ := e.superset (mem_image_of_mem j₂ (mem_image_of_mem _ (mem_range_self
        (⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ : unitSquare))))
      obtain ⟨y', -, hy'⟩ := (hg.eq_iff _ _).1 hq
      exact CobordismGraph.chart_ne_inEnd B.graph _ (plaque_mem_nhd B.graph (0 : Fin 1) _) y' hy'
  have hVad : ∀ a, (cobordismWithCoupon X cV (fV a)).IsAdmissible := fun a =>
    (hgl a).isAdmissible hWm (isAdmissible_capBall M row hrow (y a))
  -- the component of the ball
  have : LocallyConnectedSpace X.toBordismB.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) _
  obtain ⟨x₀, hx₀, -⟩ := exists_mem_couponImage B.graph (0 : Fin 1)
  let U : Opens X.toBordismB.carrier :=
    ⟨connectedComponent (j₂ x₀), isOpen_connectedComponent⟩
  have hUc : IsClosed (U : Set X.toBordismB.carrier) := isClosed_connectedComponent
  have hUconn : IsConnected (U : Set X.toBordismB.carrier) := isConnected_connectedComponent
  have hj₂U : range j₂ ⊆ U := by
    have : PreconnectedSpace B.toBordismB.carrier := by
      suffices h : ∀ M : CGP.UnitBall.Model,
          PreconnectedSpace (capBall M row hrow 0).toBordismB.carrier from h M
      intro M
      first
        | exact (CGP.UnitBall.Model.connectedSpace M).toPreconnectedSpace
        | exact M.connectedSpace.toPreconnectedSpace
        | exact (CGP.UnitBall.connectedSpace M).toPreconnectedSpace
        | exact (Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected :
            PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
        | exact inferInstanceAs (PreconnectedSpace M.carrier)
        | (dsimp only [capBall]; infer_instance)
        | (have aux : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
              (ι : Y → EuclideanSpace ℝ (Fin 3)), Continuous ι → Function.Injective ι →
              range ι = Metric.closedBall 0 1 → PreconnectedSpace Y := by
             intro Y _ _ ι hc hi hr
             refine ⟨(hc.isClosedEmbedding hi).isInducing.isPreconnected_image.1 ?_⟩
             rw [image_univ, hr]
             exact (convex_closedBall _ _).isPreconnected
           cases M
           refine aux _ ?_ ?_ (by assumption)
           · first
               | assumption
               | exact ContMDiff.continuous (by assumption)
               | exact Topology.IsEmbedding.continuous (by assumption)
           · first
               | assumption
               | exact Topology.IsEmbedding.injective (by assumption))
        | (cases M
           assumption)
    exact (isPreconnected_range hg.continuous_right).subset_connectedComponent (mem_range_self x₀)
  have : Nonempty U := hUconn.nonempty.to_subtype
  obtain ⟨T₀, hT₀⟩ := X.exists_isPartGraph U hUc
  obtain ⟨N, hN, f, hf⟩ := X.toBordismB.exists_partModel U hUc hUconn
  have hNne : Nonempty N.carrier := hN.toNonempty
  obtain ⟨Q, hQ⟩ := (T₀.mapDiffeomorph f hf).exists_graph_eq
  let Ff : X.toBordismB.carrier → N.carrier := fun x =>
    if h : x ∈ U then f ⟨x, h⟩ else Classical.arbitrary _
  have hFf : ∀ x : U, Ff x = f x := fun x => dif_pos x.2
  have hFd : ∀ x ∈ U, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 3) Ff x := fun x hx =>
    ((contMDiffAt_subtype_iff (U := U) (f := Ff) (x := ⟨x, hx⟩)).1
      ((f.contMDiff ⟨x, hx⟩).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hFf))).mdifferentiableAt (by simp)
  have hFi : InjOn Ff U := fun x hx x' hx' e => by
    rw [hFf ⟨x, hx⟩, hFf ⟨x', hx'⟩] at e
    exact congrArg Subtype.val (f.injective e)
  have hQs : Q.graph.strands = (fun z => ⟨Ff z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡 3) Ff z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡 3) Ff z.1 z.2.2.1, z.2.2.2⟩) ''
        (X.graph.figure.part U).1 := by
    rw [hQ, ← hT₀]
    show _ '' T₀.strands = _ '' (_ '' T₀.strands)
    rw [image_image]
    refine image_congr fun z _ => ?_
    have e : mfderiv (𝓡∂ (2 + 1)) (𝓡 3) (Ff ∘ Subtype.val) z.1 =
        (mfderiv (𝓡∂ (2 + 1)) (𝓡 3) Ff z.1.1).comp
          (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Subtype.val : U → _) z.1) :=
      mfderiv_comp z.1 (hFd _ z.1.2)
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
    rw [show (Ff ∘ Subtype.val : U → N.carrier) = f from funext hFf] at e
    refine Sigma.ext (hFf z.1).symm (heq_of_eq ?_)
    exact Prod.ext (DFunLike.congr_fun e z.2.1) (Prod.ext (DFunLike.congr_fun e z.2.2.1) rfl)
  have hQc : Q.graph.coupons = (fun w => (Ff ∘ w.1, w.2)) '' (X.graph.figure.part U).2 := by
    rw [hQ, ← hT₀]
    show _ '' T₀.coupons = _ '' (_ '' T₀.coupons)
    rw [image_image]
    exact image_congr fun z _ => Prod.ext (funext fun q => (hFf (z.1 q)).symm) rfl
  obtain ⟨c, hrange, harr, hfalse, htrue, hother⟩ :=
    exists_coupon_of_capBall M hrow 0 hW hg h1' h2 hj₂U hFi hFd Q hQs hQc
  obtain ⟨fQ, hfQ, -⟩ := exists_castFamily (k := k) harr g
  -- a projective colour
  obtain ⟨p, hp, hpP⟩ : ∃ e ∈ Q.graph.strands, Projective e.2.2.2 := by
    obtain ⟨a, ha, hPa⟩ := hP
    obtain ⟨w, hw, hwc, -⟩ := exists_point_of_mem_ends Q.diagram (hfalse.symm ▸ ha)
    exact ⟨_, mem_image_of_mem _ hw, by rwa [← hwc] at hPa⟩
  have hren := fun (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      (o : Manifold.Orientation (𝓡 3) N) (T : InManifold C o)
      (hT : ∃ e ∈ T.strands, Projective e.2.2.2) =>
    (Lyubashenko.renormalized_invariant_proved hC h1 hθ hu).2 hF hm hε hθF hΛ hΛi hdp hdm hd hD
      ht T hT
  have hpa : ∀ a, p ∈ (drawingWithCoupon Q c (fQ a)).graph.strands := fun _ => hp
  choose z hz using fun a =>
    (hren N.carrier N.orientation (drawingWithCoupon Q c (fQ a)).graph ⟨p, hpa a, hpP⟩).1 p
      (hpa a) hpP
  have h𝒢' : ∃ top, ∃ a ∈ Q.diagram.ends c top, a.1 ∈ 𝒢 := ⟨false, hfalse.symm ▸ h𝒢⟩
  obtain ⟨ψ, hψ, hψinv⟩ := exists_linearMap_renormalizedValue hC h1 hθ hu hF hm hε hθF hΛ hΛi
    hdp hdm hd hD ht Q ⟨p, hp, hpP⟩ hF𝒢 c h𝒢' hother fQ hz
  -- the value of the component
  have hval : ∀ a, partValue θ hF Λ t D (D / dm) (cobordismWithCoupon X cV (fV a)) U = z a := by
    intro a
    have hsymm : ∀ x, f.symm (f x) = x := f.symm_apply_apply
    have hQT : Q.graph.mapDiffeomorph f.symm hf.diffeomorph_symm = T₀ := by
      rw [hQ]
      exact mapDiffeomorph_symm_cancel T₀ f hf f.symm hf.diffeomorph_symm hsymm
    let Ta := (drawingWithCoupon Q c (fQ a)).graph.mapDiffeomorph f.symm hf.diffeomorph_symm
    have hTa : (cobordismWithCoupon X cV (fV a)).IsPartGraph U Ta := by
      have hb := hT₀
      rw [← hQT] at hb
      refine Prod.ext ?_ ?_
      · show _ = {z ∈ (graphWithCoupon X.graph cV (fV a)).figure.1 | _}
        rw [figure_fst_graphWithCoupon]
        exact congrArg Prod.fst hb
      · refine Eq.trans ?_ (part_snd_graphWithCoupon X.graph cV (fV a) U).symm
        rw [← congrArg Prod.snd hb, himg, show Arrow.mk (fV a) = Arrow.mk (fQ a) from
          (hfV a).trans (hfQ a).symm]
        show _ '' (_ '' (Figure.image (𝓡 3) Q.chart (withCoupon Q.diagram c (fQ a)).figure).2) =
          _ '' (_ '' (_ '' (Figure.image (𝓡 3) Q.chart Q.diagram.figure).2))
        have hr := image_snd_recolourSquare (𝓡 3) Q.chart (Arrow.mk (fQ a))
          (K := range (unitSquare.domRestrict (Q.diagram.plaque c)))
          (F := Q.diagram.figure) (F' := (withCoupon Q.diagram c (fQ a)).figure) ?_
          (figure_snd_withCoupon Q.diagram c (fQ a))
        · rw [hr, hrange]
          refine ((congrArg (Set.image _) (image_comp_recolourSquare
            fun w _ e => f.symm.injective.image_injective e)).trans (image_comp_recolourSquare
            fun w _ e => Subtype.val_injective.image_injective e)).trans ?_
          refine congrArg (fun K => recolourSquare K (Arrow.mk (fQ a)) '' _) ?_
          rw [image_image, image_image]
          refine (image_congr fun x hx => ?_).trans (image_id' _)
          obtain ⟨x, hx, rfl⟩ := hx
          show ((f.symm (Ff (j₂ x)) : U) : X.toBordismB.carrier) = j₂ x
          rw [hFf ⟨j₂ x, hj₂U ⟨x, rfl⟩⟩, hsymm]
        · rintro _ ⟨c', rfl⟩ e
          exact (Q.injOn_chart.image_eq_image_iff
            (range_subset_iff.2 fun (q : unitSquare) => Q.support_subset_nhd
              (Or.inr (mem_iUnion.2 ⟨c', q.1, q.2, rfl⟩)))
            (range_subset_iff.2 fun (q : unitSquare) => Q.support_subset_nhd
              (Or.inr (mem_iUnion.2 ⟨c, q.1, q.2, rfl⟩)))).1 e
    have hex : (cobordismWithCoupon X cV (fV a)).IsPartValue θ hF Λ t D (D / dm) U (z a) := by
      refine ⟨N, hN, f, hf, Ta, hTa, InManifold.exists_strand_mapDiffeomorph f.symm
        hf.diffeomorph_symm
        ⟨p, hpa a, hpP⟩, p.2.2.2, ?_⟩
      have key : ∀ T' : InManifold C N.orientation, T' = (drawingWithCoupon Q c (fQ a)).graph →
          Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T' p.2.2.2 (z a) := by
        rintro _ rfl
        exact hz a
      exact key _ (mapDiffeomorph_symm_cancel (drawingWithCoupon Q c (fQ a)).graph f.symm
        hf.diffeomorph_symm f hf f.apply_symm_apply)
    exact (dif_pos ⟨_, hex⟩).trans (DecoratedCobordism.IsPartValue.unique
      (fun N _ _ _ _ _ _ o T hT => (hren N o T hT).2) (Exists.choose_spec ⟨_, hex⟩) hex)
  -- the other components
  set rest : k := ∏ᶠ U' ∈ components X \ {U}, partValue θ hF Λ t D (D / dm) X U'
  have hU : U ∈ components X := ⟨hUc, hUconn⟩
  have hZa : ∀ a, Z (cobordismWithCoupon X cV (fV a)) =
      ((D / dm) ^ X.weight * rest) * z a := by
    intro a
    let pv : Opens X.toBordismB.carrier → k :=
      partValue θ hF Λ t D (D / dm) (cobordismWithCoupon X cV (fV a))
    rw [hZ.parts]
    show (D / dm) ^ X.weight * ∏ᶠ U' ∈ components X, pv U' = _
    rw [← insert_eq_of_mem hU, ← insert_sdiff_singleton, finprod_mem_insert _ (by simp)
      ((finite_components X).subset sdiff_subset), show pv U = z a from hval a,
      show (∏ᶠ U' ∈ components X \ {U}, pv U') = rest from finprod_mem_congr rfl fun U' hU' => ?_]
    · ring
    have hdis : Disjoint (couponImage X.graph cV) (U' : Set X.toBordismB.carrier) := by
      rw [himg]
      refine disjoint_left.2 fun x hx hxU => hU'.2 (Opens.ext ?_)
      have hxm : x ∈ (U : Set X.toBordismB.carrier) := hj₂U (image_subset_range _ _ hx)
      exact (((hU'.1.2.isPreconnected.subset_connectedComponent hxU).trans
        (connectedComponent_eq hxm).symm.subset)).antisymm
        ((connectedComponent_eq hxm).subset.trans
          (IsClopen.connectedComponent_subset ⟨hU'.1.1, U'.isOpen⟩ hxU))
    have e : (cobordismWithCoupon X cV (fV a)).IsPartValue θ hF Λ t D (D / dm) U' =
        X.IsPartValue θ hF Λ t D (D / dm) U' := by
      funext z'
      unfold DecoratedCobordism.IsPartValue DecoratedCobordism.IsPartGraph
      rw [← part_graphWithCoupon_of_disjoint X.graph cV (fV a) hdis]
      rfl
    show partValue θ hF Λ t D (D / dm) (cobordismWithCoupon X cV (fV a)) U' = _
    simp only [partValue, e]
  let cast : (rowObj row ⟶ 𝟙_ C) →ₗ[k]
      (lineObj (Q.diagram.ends c false) ⟶ lineObj (Q.diagram.ends c true)) :=
    (Linear.rightComp k _ (eqToHom (congrArg lineObj htrue.symm))).comp
      (Linear.leftComp k _ (eqToHom (congrArg lineObj hfalse) ≫ (rowIso row).inv))
  have hcast : ∀ f, cast f = castBox hfalse.symm htrue.symm ((rowIso row).inv ≫ f) := fun f => by
    show ((eqToHom (congrArg lineObj hfalse) ≫ (rowIso row).inv) ≫ f) ≫
      eqToHom (congrArg lineObj htrue.symm) = _
    simp [castBox]
  refine ⟨((D / dm) ^ X.weight * rest) • (ψ.comp cast), fun a => ?_, fun e he f => ?_⟩
  · refine (congrArg (value hZ.congr) (Cob.homMk_comp (L := cobordismLaws C) (S := 𝟙_ _)
      (T := ⟨rowSphere row⟩) (U := 𝟙_ _) hWm (isAdmissible_capBall M row hrow (y a)) (hVad a)
      (hgl a))).trans ((hZa a).trans ?_)
    rw [LinearMap.smul_apply, smul_eq_mul]
    congr 1
    rw [hψ a, LinearMap.comp_apply, hcast, couponBox_eq_castBox Q.diagram c hfalse htrue
      ((hfQ a).trans (arrow_legColouring (row := row) (out := false) (y a) (0 : Fin 1)))]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hψinv e he (cast f), hcast, hcast,
      endsObjectMapIso_castBox]
    congr 2
    simp [rowEndsMap]
    exact congrArg (fun x => (endsObjectMapIso e _).inv ≫ (rowIso row).inv ≫ x)
      (Category.comp_id f).symm

/-- **The value of a capped filling in the colour of its coupon.**  If the colours of `𝒢` meet no
coupon of a filling of the sphere with a row that has one of them, capping is linear in the
colour of the coupon and invariant under automorphisms of the colours in `𝒢`. -/
theorem exists_linearMap_value_capBall (hC : TensorCat.IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hθ : TensorCat.IsRibbon θ)
    (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
    (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε)
    {θF : F ≅ F} (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hΛ : Λ ≠ 0) (hΛi : TensorCat.IsTwoSidedIntegral m ε Λ)
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (hd : dp * dm ≠ 0) (hD : D ^ 2 = dp * dm)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (M : CGP.UnitBall.Model) {row : List (C × Bool)} (hrow : row ≠ [])
    (hP : ∃ a ∈ row, Projective a.1)
    (Wm : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) (rowSphere row))
    (hWm : Wm.IsAdmissible) {𝒢 : Set C} (hW : AvoidsAtCoupons 𝒢 Wm) (hF𝒢 : F ∉ 𝒢)
    (h𝒢 : ∃ a ∈ row, a.1 ∈ 𝒢) :
    ∃ φ : (rowObj row ⟶ 𝟙_ C) →ₗ[k] k,
      (∀ f, value hZ.congr ((Cob.homMk (L := cobordismLaws C) (S := 𝟙_ _)
          (T := ⟨rowSphere row⟩) Wm hWm) ≫
        Cob.homMk (S := ⟨rowSphere row⟩) (T := 𝟙_ _) (capBall M row hrow f)
          (isAdmissible_capBall M row hrow f)) = φ f) ∧
      ∀ e : ∀ x : C, x ≅ x, (∀ x ∉ 𝒢, e x = Iso.refl x) →
        ∀ f : rowObj row ⟶ 𝟙_ C, φ ((rowEndsMap e row).inv ≫ f) = φ f := by
  have key := fun (n : ℕ) (y : Fin n → (rowObj row ⟶ 𝟙_ C)) =>
    exists_linearMap_value_capBall_family hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD ht hZ M
      hrow hP Wm hWm hW hF𝒢 h𝒢 y
  refine ⟨{ toFun := fun f => value hZ.congr ((Cob.homMk (L := cobordismLaws C) (S := 𝟙_ _)
              (T := ⟨rowSphere row⟩) Wm hWm) ≫
            Cob.homMk (S := ⟨rowSphere row⟩) (T := 𝟙_ _) (capBall M row hrow f)
              (isAdmissible_capBall M row hrow f))
            map_add' := fun f g => ?_
            map_smul' := fun a f => ?_ }, fun f => rfl, fun e he f => ?_⟩
  · obtain ⟨φ, h, -⟩ := key 3 ![f + g, f, g]
    exact (h 0).trans ((φ.map_add f g).trans (congrArg₂ (· + ·) (h 1).symm (h 2).symm))
  · obtain ⟨φ, h, -⟩ := key 2 ![a • f, f]
    exact (h 0).trans ((φ.map_smul a f).trans (congrArg (a • ·) (h 1).symm))
  · obtain ⟨φ, h, hinv⟩ := key 2 ![(rowEndsMap e row).inv ≫ f, f]
    exact (h 0).trans ((hinv e he f).trans (h 1).symm)

end FieldTheoryResults.DGGPR
