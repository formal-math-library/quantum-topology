/-
Maps of a bordism supported in a column, and the figures they move.
-/
import Canon.Lemmas.DGGPR.CubeFamily
import Canon.Lemmas.DGGPR.LawsHold.CollarAbsorption
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Maps supported in a column

A diffeomorphism of space with compact support in the domain of a chart acts on a bordism as an
identification that keeps the collars.  The figure that a chart shows is moved with it.

## Main results

* `DGGPR.Spanning.exists_implant_bordismEquiv`.
* `DGGPR.Spanning.map_sup_image`, `DGGPR.Spanning.figureImage_map`,
  `DGGPR.Spanning.figureImage_congr`.
* `DGGPR.IsProductEnd.congr_height`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter

noncomputable section

universe v u

namespace DGGPR

section Points

variable {C : Type u} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- A pushed point depends only on the germ of the map. -/
theorem pushPoint_congr {f g : ℝ × ℝ × ℝ → X}
    (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) (h : f =ᶠ[𝓝 w.1] g) :
    pushPoint f w = pushPoint g w :=
  figurePoint_ext h.self_of_nhds (by rw [h.mfderiv_eq]; rfl) (by rw [h.mfderiv_eq]; rfl) _

/-- A map of space before a chart moves the point and its vectors. -/
theorem pushPoint_comp {φ : ℝ × ℝ × ℝ → X} {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (f z.1))
    (hf : DifferentiableAt ℝ f z.1) :
    pushPoint (φ ∘ f) z =
      pushPoint φ (f z.1, fderiv ℝ f z.1 z.2.1, fderiv ℝ f z.1 z.2.2.1, z.2.2.2) := by
  unfold pushPoint
  rw [mfderiv_comp z.1 hφ hf.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- Over one point an immersion keeps coloured points with two vectors apart. -/
theorem eq_of_pushPoint_eq {φ : ℝ × ℝ × ℝ → X}
    {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (h : pushPoint φ z = pushPoint φ z')
    (hz : z.1 = z'.1)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z.1)) : z = z' := by
  obtain ⟨x, v, w, c⟩ := z
  obtain ⟨x', v', w', c'⟩ := z'
  obtain rfl : x = x' := hz
  simp only [pushPoint, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  rw [hinj h1, hinj h2]

end Points

/-- A product end only sees the chart near the height of the face. -/
theorem IsProductEnd.congr_height {C : Type u} {F : BordismB.ClosedOrientedManifold 2}
    {X : Type*} {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)}
    {φ φ' : ℝ × ℝ × ℝ → X} {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {p : MarkedPoint C F} (h : IsProductEnd c N φ top a p) {η : ℝ} (hη : 0 < η)
    (he : ∀ x : ℝ × ℝ × ℝ, |x.2.2 - level top| < η → φ' x = φ x) :
    IsProductEnd c N φ' top a p := by
  obtain ⟨hc, hs, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hga, hgv, hpr⟩ := h
  obtain ⟨δ', hδ', hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hlim.eventually (Metric.ball_mem_nhds _ hη)).and (Ioo_mem_nhdsGT hδ))
  refine ⟨hc, hs, g, k, U, δ', hU, haU, hδ', hk.mono fun u hu => (hnear hu).2,
    fun u hu => hk01 u (hnear hu).2, hlim, hga, hgv, fun q hq u hu => ?_⟩
  obtain ⟨hd, huδ⟩ := hnear hu
  exact ⟨(hpr q hq u huδ).1, (he _ hd).trans (hpr q hq u huδ).2⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Spanning

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
  [IsManifold (𝓡∂ (2 + 1)) ∞ Y]

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
/-- A map before a chart moves a figure of space first. -/
theorem figureImage_map {φ : ℝ × ℝ × ℝ → X} {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : Figure C}
    (hφ : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (f z.1))
    (hf : Differentiable ℝ f) :
    Figure.image (𝓡∂ (2 + 1)) φ (F.map f) = Figure.image (𝓡∂ (2 + 1)) (φ ∘ f) F := by
  refine Prod.ext ?_ ?_
  · show pushPoint φ '' (_ '' F.1) = pushPoint (φ ∘ f) '' F.1
    rw [image_image]
    exact image_congr fun z hz => (pushPoint_comp z (hφ z hz) (hf _)).symm
  · ext w
    simp only [Figure.image, Figure.map, mem_ofPred_eq, exists_mem_image]
    rfl

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
/-- Charts that agree near the ribbons and on the coupons show the same figure. -/
theorem figureImage_congr {φ φ' : ℝ × ℝ × ℝ → X} {F : Figure C}
    (h1 : ∀ z ∈ F.1, φ =ᶠ[𝓝 z.1] φ') (h2 : ∀ w ∈ F.2, ∀ q, φ (w.1 q) = φ' (w.1 q)) :
    Figure.image (𝓡∂ (2 + 1)) φ F = Figure.image (𝓡∂ (2 + 1)) φ' F := by
  refine Prod.ext ?_ ?_
  · show pushPoint φ '' F.1 = pushPoint φ' '' F.1
    exact image_congr fun z hz => pushPoint_congr z (h1 z hz)
  · ext w
    simp only [Figure.image, mem_ofPred_eq]
    refine exists_congr fun w₀ => and_congr_right fun hw₀ => ?_
    rw [show φ ∘ w₀.1 = φ' ∘ w₀.1 from funext fun q => h2 w₀ hw₀ q]

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ Y] in
/-- A map of a figure and a figure shown by a chart. -/
theorem map_sup_image {χ : ℝ × ℝ × ℝ → X} {j : X → Y} {rest : BordismFigure C X} {F : Figure C}
    (hχ : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ z.1)
    (hj : ∀ z ∈ F.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (χ z.1)) :
    BordismFigure.map j (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ F) =
      rest.map j ⊔ Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) F := by
  rw [Figure.image_comp (I := 𝓡∂ (2 + 1)) (I' := 𝓡∂ (2 + 1)) χ j F hχ hj]
  exact Prod.ext (image_union _ _ _) (image_union _ _ _)

/-- **A supported map of space implanted in a bordism.** -/
theorem exists_implant_bordismEquiv {M N : BordismB.ClosedOrientedManifold 2}
    (B : BordismB M N) {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (hpos : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.orientation χ p)
    {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hS : ContDiff ℝ ∞ S) (hb : Function.Bijective S)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ S x (1, 0, 0)) (fderiv ℝ S x (0, 1, 0))
      (fderiv ℝ S x (0, 0, 1)))
    {Cpt : Set (ℝ × ℝ × ℝ)} (hC : IsCompact Cpt) (hCU : Cpt ⊆ U) (hid : ∀ x ∉ Cpt, S x = x) :
    ∃ H : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv B B H ∧ (∀ z ∈ U, H (χ z) = χ (S z)) ∧
        ∀ x ∉ χ '' Cpt, H x = x := by
  have hSU : MapsTo S U U := fun z hz => by
    by_contra hne
    have e : S z = z := hb.1 (hid _ fun h => hne (hCU h))
    exact hne (e.symm ▸ hz)
  have hloc : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ z := fun z hz =>
    (hpos z hz).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hU.mem_nhds hz) fun y hy => hχ.contMDiffAt (hU.mem_nhds hy))
  have hSo : ∀ z, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) S z := fun z =>
    preservesAt_space_of_det3_pos (hdet z)
  have hSloc : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ S z := fun z =>
    (hSo z).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => hS.contMDiff y)
  set F := Manifold.implantOn χ U S with hF
  have hbij : Function.Bijective F := by
    refine ⟨Manifold.injective_implantOn hinj hb.1 hSU, fun y => ?_⟩
    by_cases hy : y ∈ χ '' U
    · obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨z', rfl⟩ := hb.2 z
      have hz' : z' ∈ U := by
        by_contra hne
        rw [hid z' fun h => hne (hCU h)] at hz
        exact hne hz
      exact ⟨χ z', Manifold.implantOn_apply hinj S hz'⟩
    · exact ⟨y, Manifold.implantOn_of_notMem S hy⟩
  have hFloc : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F := fun x =>
    Manifold.isLocalDiffeomorphAt_implantOn hU hloc hinj hC hCU hSloc hid hSU x
  have hclosed : IsClosed (χ '' Cpt) :=
    Manifold.isClosed_image_of_isLocalDiffeomorphAt hloc hC hCU
  have hout : ∀ x ∉ χ '' Cpt, F x = x := fun x hx =>
    Manifold.implantOn_of_notMem_image hinj hid hx
  have hor : B.orientation.Preserves B.orientation F := by
    intro x
    by_cases hx : x ∈ χ '' U
    · obtain ⟨z, hz, rfl⟩ := hx
      refine (hpos z hz).of_comp_right ?_ ((hFloc (χ z)).mdifferentiableAt (by simp))
        ((hloc z hz).mdifferentiableAt (by simp))
      have h := (hpos _ (hSU hz)).comp (hSo z) ((hloc _ (hSU hz)).mdifferentiableAt (by simp))
        (hS.differentiable (by simp) z).mdifferentiableAt
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hz] with y hy
      exact (Manifold.implantOn_apply hinj S hy).symm
    · have hx' : x ∉ χ '' Cpt := fun h => hx (image_mono hCU h)
      refine (Manifold.Orientation.preservesAt_id B.orientation x).congr_of_eventuallyEq ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds hx'] with y hy
      exact (hout y hy).symm
  have hcollar : ∀ {L : BordismB.ClosedOrientedManifold 2}
      (c : EuclideanHalfSpace 1 × L.carrier → B.carrier), Continuous c →
      (∀ y, c (Manifold.halfLineMk 0, y) ∈ (𝓡∂ (2 + 1)).boundary B.carrier) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε → F (c p) = c p := by
    intro L c hc hbd
    obtain ⟨V, V', hV, -, h0, hV', hVV⟩ := generalized_tube_lemma
      (isCompact_singleton (x := Manifold.halfLineMk 0)) (isCompact_univ (X := L.carrier))
      (hclosed.isOpen_compl.preimage hc) (by
        rintro ⟨u, y⟩ ⟨rfl, -⟩ ⟨z, hz, hzy⟩
        have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (χ z) :=
          MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
            ((hloc z (hCU hz)).mdifferentiableAt (by simp))
            (by
              obtain ⟨A, hA, -⟩ := hpos z (hCU hz)
              rw [show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ z : ℝ × ℝ × ℝ → _) = A from
                funext fun v => (hA v).symm]
              exact A.surjective)
            BoundarylessManifold.isInteriorPoint
        exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint
          (hzy ▸ hbd y))
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.1 (hV.preimage Manifold.continuous_halfLineMk) 0 (h0 rfl)
    refine ⟨ε, hε, fun p hp => hout _ ?_⟩
    have hu : p.1 ∈ V := by
      rw [← Manifold.halfLineMk_coord p.1]
      refine hball ?_
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (Manifold.halfLineCoord_nonneg p.1)]
      exact hp
    exact hVV (show (p.1, p.2) ∈ V ×ˢ V' from ⟨hu, hV' (mem_univ _)⟩)
  refine ⟨hFloc.diffeomorphOfBijective hbij, ⟨hor, ?_, ?_⟩,
    fun z hz => Manifold.implantOn_apply hinj S hz, hout⟩
  · refine hcollar B.inCollar B.isLocalDiffeomorph_inCollar.contMDiff.continuous fun y => ?_
    rw [B.boundary_eq]
    exact Or.inl ⟨_, (Manifold.halfLineCoord_mk 0).trans (max_self 0), rfl⟩
  · refine hcollar B.outCollar B.isLocalDiffeomorph_outCollar.contMDiff.continuous fun y => ?_
    rw [B.boundary_eq]
    exact Or.inr ⟨_, (Manifold.halfLineCoord_mk 0).trans (max_self 0), rfl⟩

end Spanning

end DGGPR

end
