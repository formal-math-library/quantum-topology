/-
The vector of a filling is linear in the colour of a coupon.
-/
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.DefectTQFT.Proofs.FRS.ClosedSubstitution
import Canon.DefectTQFT.Proofs.FRS.DrawingLinearity
import Canon.Lemmas.CGP.PresentationMeridian
import Canon.DefectTQFT.Proofs.RT.CouponChange

/-!
# Linearity in the colour of a coupon

The surgery invariant reads the colour of a coupon through the value of diagrams, which is linear
in it.  Hence the numbers of closed cobordisms, and so the vectors of fillings, are linear in the
colour of each coupon.

## Main results

* `DefectTQFT.RT.sum_mul_closedValue_withCoupon_eq_zero`: closed cobordisms.
* `DefectTQFT.RT.sum_smul_vector_withCoupon_eq_zero`: fillings.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR

noncomputable section

universe w w' v u

namespace DefectTQFT.RT

section Recolouring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {k : Type w} [Semiring k] [Preadditive C] [Linear k C] {ι : Type w'}
  [Fintype ι] {t : ι → k}

/-- Recolourings of the ribbons of diagrams with a changed coupon. -/
theorem exists_isRecolouring_withCoupon {Λ Λ' : Diagram A B} {n : ℕ}
    {κ : Fin n → Fin Λ.graph.ribbons} {V : Fin n → C} (h : Λ.IsRecolouring κ V Λ')
    (c : Fin Λ.graph.coupons)
    {f : ι → (Λ.graph.baseColour Λ.colouring.ribbon c false ⟶
      Λ.graph.baseColour Λ.colouring.ribbon c true)} (hf : ∑ a, t a • f a = 0) :
    ∃ (c' : Fin Λ'.graph.coupons)
      (f' : ι → (Λ'.graph.baseColour Λ'.colouring.ribbon c' false ⟶
        Λ'.graph.baseColour Λ'.colouring.ribbon c' true)),
      ∑ a, t a • f' a = 0 ∧
        ∀ a, (withCoupon Λ c (f a)).IsRecolouring κ V (withCoupon Λ' c' (f' a)) := by
  obtain ⟨c', hc'⟩ := h.1.superset ⟨c, rfl⟩
  obtain ⟨f', hf', hlin⟩ := exists_castFamily (k := k) (congrArg Prod.snd hc') f
  refine ⟨c', f', hlin t hf, fun a => ⟨?_, h.2⟩⟩
  rw [figure_snd_withCoupon, figure_snd_withCoupon, h.1, hf' a]
  exact congrArg (fun K => recolourSquare (range K) _ '' _) (congrArg Prod.fst hc')

end Recolouring

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} {ι : Type w'} [Fintype ι]
  {t : ι → k}

/-- Presented diagrams with a changed coupon have linearly dependent evaluations. -/
theorem sum_mul_eval_withCoupon_eq_zero (hθ : TensorCat.IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty} (c : Fin G.graph.coupons)
    {f : ι → (G.graph.baseColour G.colouring.ribbon c false ⟶
      G.graph.baseColour G.colouring.ribbon c true)} (hf : ∑ a, t a • f a = 0) {F : ι → k}
    (hF : ∀ a, ∃ E, (withCoupon G c (f a)).IsPresentedBy E ∧
      RibbonDiagramB.eval θ E = F a • 𝟙 (𝟙_ C)) :
    ∑ a, t a * F a = 0 := by
  choose E hE hev using hF
  have key := sum_smul_presentedVal_withCoupon_eq_zero G hθ Boundary.isCentred_empty
    Boundary.isCentred_empty hf
  simp only [presentedVal_of_isPresentedBy hθ (hE _)] at key
  have key' : ∑ a, t a • RibbonDiagramB.eval θ (E a) = 0 :=
    calc ∑ a, t a • RibbonDiagramB.eval θ (E a)
        = (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).inv ≫
          (∑ a, t a • (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).hom ≫
            RibbonDiagramB.eval θ (E a) ≫
              (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).inv) ≫
          (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).hom := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id,
              Category.comp_id, Iso.inv_hom_id_assoc]
      _ = 0 := by erw [key, Limits.zero_comp, Limits.comp_zero]
  have key'' : ∑ a, (t a * F a) • 𝟙 (𝟙_ C) = 0 :=
    (Finset.sum_congr rfl fun a _ => by
      rw [hev a]; exact mul_smul (t a) (F a) (𝟙 (𝟙_ C))).trans key'
  rw [← Finset.sum_smul] at key''
  refine h1.1 ?_
  rw [map_zero]
  exact (Algebra.algebraMap_eq_smul_one _).trans key''

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- Surgery presentations of graphs with a changed coupon. -/
theorem exists_presentation_withCoupon {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) M} {T : InManifold C o}
    {m : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin m → Fin Λ.graph.ribbons}
    (hP : CGP.IsSurgeryPresentation Tb φ Λ κ T) {z : (unitSquare → M) × Arrow C}
    (hz : z ∈ T.figure.2) {P Q : C} {φ₀ : P ⟶ Q} (hφ₀ : z.2 = Arrow.mk φ₀) (f : ι → (P ⟶ Q))
    (hf : ∑ a, t a • f a = 0) :
    ∃ (c : Fin Λ.graph.coupons)
      (fΛ : ι → (Λ.graph.baseColour Λ.colouring.ribbon c false ⟶
        Λ.graph.baseColour Λ.colouring.ribbon c true)),
      ∑ a, t a • fΛ a = 0 ∧ ∀ (a : ι) (T' : InManifold C o),
        T'.figure = (T.figure.1, recolourSquare (range z.1) (Arrow.mk (f a)) '' T.figure.2) →
          CGP.IsSurgeryPresentation Tb φ (withCoupon Λ c (fΛ a)) κ T' := by
  obtain ⟨hsurg, hκ, hann, hfig⟩ := hP
  obtain ⟨_, ⟨c, rfl⟩, harr, hs⟩ := (congrArg Prod.snd hfig).subset hz
  obtain ⟨fΛ, hfΛ, hlin⟩ := exists_castFamily (k := k)
    (show Arrow.mk (Λ.colouring.coupon c) = Arrow.mk φ₀ from harr.symm.trans hφ₀) f
  have hlink : ∀ c (q : unitSquare),
      CGP.sphereChart (Λ.plaque c q) ∈ (L.complement : Set _) := by
    intro c q
    rw [SetLike.mem_coe, Knot.Link.mem_complement]
    intro i s hs
    obtain ⟨ε, hε, hA⟩ := (hann i).2.2
    have h1 := hA (s / (2 * Real.pi)) 0 ⟨le_rfl, zero_le_one⟩
    have h2 : 2 * Real.pi * (s / (2 * Real.pi)) = s := by field_simp
    simp only [zero_mul, zero_smul, add_zero, Complex.ofReal_zero, h2] at h1
    rw [Tb.core' i, hs] at h1
    have h3 : Λ.strand (κ i) (s / (2 * Real.pi)) = Λ.plaque c q := CGP.sphereChart_injective h1
    have hper := (Λ.annular_periodic (κ i) (hann i).1).1.sub_int_mul_eq
      (x := s / (2 * Real.pi)) ⌊s / (2 * Real.pi)⌋
    rw [mul_one] at hper
    obtain ⟨e, top, hleg, -⟩ := Λ.strand_plaque (κ i) c (Int.fract (s / (2 * Real.pi))) q
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ q.2 (hper.trans h3)
    exact Λ.graph.annular_not_leg _ _ _ _ (hann i).1 hleg
  have hinj : InjOn (φ ∘ CGP.sphereChart)
      (⋃ c, range (unitSquare.domRestrict (Λ.plaque c))) := by
    intro x hx y hy e
    obtain ⟨c₁, q₁, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨c₂, q₂, rfl⟩ := mem_iUnion.1 hy
    exact CGP.sphereChart_injective (hsurg.injOn (hlink c₁ q₁) (hlink c₂ q₂) e)
  refine ⟨c, fΛ, hlin t hf, fun a T' hT' => ⟨hsurg, hκ, hann, hT'.trans (Prod.ext ?_ ?_)⟩⟩
  · show T.figure.1 = _
    rw [hfig]
    rfl
  · refine Eq.trans ?_ (image_snd_recolourSquare (𝓡∂ (2 + 1)) (φ ∘ CGP.sphereChart)
      (K := range (unitSquare.domRestrict (Λ.plaque c))) (Arrow.mk (fΛ a))
      (F := ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2)) ?_
      (figure_snd_withCoupon Λ c (fΛ a))).symm
    · show _ '' T.figure.2 = _
      rw [hs.range_eq, range_comp, hfΛ a, congrArg Prod.snd hfig]
    · rintro _ ⟨c', rfl⟩ e
      exact (hinj.image_eq_image_iff (subset_iUnion_of_subset c' Subset.rfl)
        (subset_iUnion_of_subset c Subset.rfl)).1 e

/-- **Closed cobordisms: linearity in a coupon, the connected case.** -/
theorem sum_mul_closedValue_withCoupon_eq_zero_of_connected (Z : RTTheory k θ D)
    (P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hP : ConnectedSpace P.toBordismB.carrier) (c : Fin P.graph.diagram.graph.coupons)
    {f : ι → (P.graph.diagram.graph.baseColour P.graph.diagram.colouring.ribbon c false ⟶
      P.graph.diagram.graph.baseColour P.graph.diagram.colouring.ribbon c true)}
    (hf : ∑ a, t a • f a = 0) :
    ∑ a, t a * closedValue Z.map Z.unit (cobordismWithCoupon P c (f a)) = 0 := by
  classical
  obtain ⟨T₀, hT₀, ⟨_, hmod, hD, inst, m, L, Tb, φ, Λ, κ, F₀, hpres, hrec, -⟩, -⟩ :=
    SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT P hP
  choose T hT hval using fun a => Z.exists_closedValue_eq (cobordismWithCoupon P c (f a)) hP
  obtain ⟨z, hz, hzc, hzr⟩ := exists_mem_figure_snd P.graph c
  obtain ⟨cΛ, fΛ, hfΛ, hpresT⟩ := exists_presentation_withCoupon hpres
    (show z ∈ T₀.figure.2 from (show T₀.figure = P.graph.figure from hT₀) ▸ hz) hzc f hf
  let T' : ι → InManifold C P.toBordismB.orientation := T
  have hTa : ∀ a, CGP.IsSurgeryPresentation Tb φ (withCoupon Λ cΛ (fΛ a)) κ (T' a) := fun a => by
    refine hpresT a (T' a) ((show (T' a).figure = _ from hT a).trans ?_)
    show (graphWithCoupon P.graph c (f a)).figure = _
    rw [show T₀.figure = P.graph.figure from hT₀, hzr]
    exact Prod.ext (figure_fst_graphWithCoupon _ _ _) (figure_snd_graphWithCoupon _ _ _)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    have := hmod.1.1.1
    TensorCat.IsTensor.unit_end
  choose Λ' E hΛ' _ _ using hrec
  choose c' f' hf' hrec' using fun col => exists_isRecolouring_withCoupon (hΛ' col) cΛ hfΛ
  choose E' hE' using fun col a =>
    (withCoupon (Λ' col) (c' col) (f' col a)).exists_isPresentedBy_expression
  let F : ι → (Fin m → TensorCat.SimpleClass C) → k :=
    fun a col => TensorCat.endScalar k (RibbonDiagramB.eval θ (E' col a))
  have hev : ∀ a col, RibbonDiagramB.eval θ (E' col a) = F a col • 𝟙 (𝟙_ C) :=
    fun a col => (TensorCat.endScalar_smul_id_eq hu _).symm
  let s := ReshetikhinTuraev.surgeryFactor k θ D ((L.linkingMatrix fun j =>
      (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature m
  have hz' : ∀ a, closedValue Z.map Z.unit (cobordismWithCoupon P c (f a)) =
      ReshetikhinTuraev.anomalyFactor k θ D P.weight *
        (s * ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) * F a col) := fun a =>
    hval a _ ⟨hmod, hD, inst, m, L, Tb, φ, withCoupon Λ cΛ (fΛ a), κ, F a, hTa a,
      fun col => ⟨_, E' col a, hrec' col a, hE' col a, hev a col⟩,
      by rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul]⟩
  simp only [hz', mul_left_comm (t _), ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun col _ => ?_
  simp only [mul_left_comm (t _), ← Finset.mul_sum]
  rw [sum_mul_eval_withCoupon_eq_zero hmod.1.1.2 hu (c' col) (hf' col)
    (F := fun a => F a col) fun a => ⟨E' col a, hE' col a, hev a col⟩, mul_zero]

/-- **Closed cobordisms: linearity in a coupon.** -/
theorem sum_mul_closedValue_withCoupon_eq_zero (Z : RTTheory k θ D)
    (V : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (c : Fin V.graph.diagram.graph.coupons)
    {f : ι → (V.graph.diagram.graph.baseColour V.graph.diagram.colouring.ribbon c false ⟶
      V.graph.diagram.graph.baseColour V.graph.diagram.colouring.ribbon c true)}
    (hf : ∑ a, t a • f a = 0) :
    ∑ a, t a * closedValue Z.map Z.unit (cobordismWithCoupon V c (f a)) = 0 := by
  obtain ⟨z, hz, hzc, hzr⟩ := exists_mem_figure_snd V.graph c
  obtain ⟨x, hx, -⟩ := exists_mem_couponImage V.graph c
  let K : Set V.toBordismB.carrier := connectedComponent x
  have : LocallyConnectedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
  have : LocallyConnectedSpace (EuclideanHalfSpace (2 + 1)) :=
    collarHomeomorph.symm.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace V.toBordismB.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) V.toBordismB.carrier
  have hK : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hc : couponImage V.graph c ⊆ K := fun y hy =>
    (DecoratedCobordism.isPreconnected_range_of_mem_figure_snd hz).subset_connectedComponent
      (hzr ▸ hx) (hzr ▸ hy)
  obtain ⟨P, j, hPj, hPr, hPw⟩ := V.exists_isPart ⟨K, hK.isOpen⟩ hK.isClosed V.weight
  obtain ⟨Q, jQ, hQj, hQr, hQw⟩ := V.exists_isPart ⟨Kᶜ, hK.compl.isOpen⟩ hK.compl.isClosed 0
  simp only [TopologicalSpace.Opens.coe_mk] at hPr hQr
  have hcompl : range jQ = (range j)ᶜ := by rw [hPr, hQr]
  have hconn : ConnectedSpace P.toBordismB.carrier := by
    refine connectedSpace_iff_univ.2 ?_
    rw [show (univ : Set P.toBordismB.carrier) = j ⁻¹' K from
      (eq_univ_of_forall fun a => show a ∈ j ⁻¹' K from hPr.subset (mem_range_self a)).symm]
    exact isConnected_connectedComponent.preimage_of_isOpenMap hPj.injective
      hPj.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap (hPr.superset)
  obtain ⟨cP, fP, hfP, hparts⟩ :=
    exists_isPart_withCoupon hPj hQj hcompl c (hPr.symm ▸ hc) hf
  have hglue : ∀ a,
      (cobordismWithCoupon P cP (fP a)).IsGluing Q (cobordismWithCoupon V c (f a)) := fun a =>
    DecoratedCobordism.isGluing_of_isPart (hparts a).1 (hparts a).2 hcompl
      (show V.weight = P.weight + Q.weight by rw [hPw, hQw, add_zero])
  simp only [Z.closedValue_of_isGluing (hglue _), ← mul_assoc, ← Finset.sum_mul,
    sum_mul_closedValue_withCoupon_eq_zero_of_connected Z P hconn cP hfP, zero_mul]

/-- **Fillings: linearity in a coupon.** -/
theorem sum_smul_vector_withCoupon_eq_zero (Z : RTTheory k θ D) {S : DecoratedSurface C}
    (M : DecoratedCobordism DecoratedSurface.empty S) (c : Fin M.graph.diagram.graph.coupons)
    {f : ι → (M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c false ⟶
      M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c true)}
    (hf : ∑ a, t a • f a = 0) :
    ∑ a, t a • fillingVector Z.map Z.unit (cobordismWithCoupon M c (f a)) = 0 := by
  refine Z.eq_zero_of_forall_value _ fun N => ?_
  obtain ⟨V, hV⟩ := DecoratedCobordism.exists_isGluing M N
  obtain ⟨cV, fV, hfV, hglue⟩ := exists_isGluing_withCoupon hV c hf
  rw [← sum_mul_closedValue_withCoupon_eq_zero Z V cV hfV]
  simp only [map_sum, map_smul, smul_eq_mul, closedValue]
  exact Finset.sum_congr rfl fun a _ => by rw [Z.vector_of_isGluing (hglue a)]

end DefectTQFT.RT

end
