/-
A coupon on a loop turned into colours of the whole loop.
-/
import Canon.DefectTQFT.Proofs.FRS.ClosedSubstitution
import Canon.DefectTQFT.Proofs.RT.Surgery.LoopRecolour
import Canon.DGGPR.Proofs.Local.RowExistence

/-!
# Colours of a loop

Let a loop of colour `G` show, in the column beside a straight strand, a combination of composites
`f i ≫ g i` with `g i ≫ f i = 1`.  Round the rest of the loop each of them shows `g i ≫ f i`, so
in a Reshetikhin–Turaev theory the vector is the combination of those of the loop of one colour.

## Main definitions

* `DefectTQFT.RT.loopStrand`: the strand beside the loop.

## Main results

* `DefectTQFT.RT.IsLoopCoords.exists_colours`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB DGGPR
open DGGPR.Spanning (column columnSlab columnFigure columnAngle slideAngle slideDomain columnPair
  slidePair strandPoints)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe v u

namespace DefectTQFT.RT

section Charts

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
  {T : ℝ × ℝ × ℝ → X} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The strand beside the loop in the column. -/
def loopStrand (T : ℝ × ℝ × ℝ → X) (p : C × Bool) : BordismFigure C X :=
  (pushPoint (loopColumn T) '' strandPoints (3 / 4) p.2 p.1, ∅)

variable (hT : IsLoopCoords o T)

include hT

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The arc outside the column is outside it. -/
theorem IsLoopCoords.outArc_notMem (a : C × Bool) :
    ∀ z ∈ loopArc T a outArc, z.1 ∉ loopColumn T '' columnSlab := by
  rintro z ⟨θ, ⟨s, ⟨hs, hs'⟩, e⟩, _, -, _, -, w, rfl⟩ ⟨q, hq, h⟩
  obtain ⟨he, -⟩ := (hT.eq_iff _ _).1 h
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (he.trans e.symm)
  obtain ⟨h1, h2⟩ := hq.2
  simp only [loopMap, comp_apply, columnAngle] at hn hs hs'
  have h5 : (n : ℝ) < 0 := by nlinarith [Real.pi_pos]
  have h6 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
  norm_cast at h5 h6
  omega

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The arc outside the chart about the rest of the loop is outside it. -/
theorem IsLoopCoords.midArc_notMem (a : C × Bool) :
    ∀ z ∈ loopArc T a midArc, z.1 ∉ loopSlide T '' columnSlab := by
  rintro z ⟨θ, ⟨s, ⟨hs, hs'⟩, e⟩, _, -, _, -, w, rfl⟩ ⟨q, hq, h⟩
  obtain ⟨he, -⟩ := (hT.eq_iff _ _).1 h
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (he.trans e.symm)
  have h1 := Spanning.strictMono_slideAngle hq.2.1
  have h2 := Spanning.strictMono_slideAngle hq.2.2
  rw [Spanning.slideAngle_low (t := -1) (by norm_num)] at h1
  rw [Spanning.slideAngle_high (t := 2) (by norm_num)] at h2
  simp only [loopMap, columnAngle] at hn h1 h2
  have h5 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h6 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
  norm_cast at h5 h6
  omega

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The strand is outside the chart about the rest of the loop. -/
theorem IsLoopCoords.strand_notMem (p : C × Bool) :
    ∀ z ∈ (loopStrand T p).1, z.1 ∉ loopSlide T '' columnSlab := by
  rintro _ ⟨_, ⟨t, -, x, -, y, -, w, rfl⟩, rfl⟩ ⟨q, hq, h⟩
  obtain ⟨-, he⟩ := (hT.eq_iff _ _).1 h
  simp only [loopMap, comp_apply, one_mul, Prod.mk.injEq] at he
  linarith [hq.1.2.2, he.2]

theorem IsLoopCoords.contMDiff_loopColumn :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (loopColumn T) :=
  hT.contMDiff.comp (ContDiff.contMDiff (by unfold loopMap columnAngle; fun_prop))

theorem IsLoopCoords.preservesAt_loopColumn (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o (loopColumn T) p := by
  have hlin : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => (q.1, 2 * q.2.1, q.2.2)) p := by fun_prop
  show (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
    ((T ∘ loopMap columnAngle fun _ => 1) ∘ fun q => (q.1, 2 * q.2.1, q.2.2)) p
  refine Manifold.Orientation.PreservesAt.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, 2 * q.2.1, q.2.2))
    (hT.preservesAt_chart (Spanning.hasDerivAt_columnAngle _) (differentiableAt_const _)
      (by positivity) one_ne_zero) (preservesAt_space_of_det3_pos ?_) ?_ hlin.mdifferentiableAt
  · have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.1, 2 * q.2.1, q.2.2))
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (((2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
      hasFDerivAt_fst.prodMk (((hasFDerivAt_fst.comp p hasFDerivAt_snd).const_mul 2).prodMk
        (hasFDerivAt_snd.comp p hasFDerivAt_snd))
    rw [h.fderiv]
    simp [det3]
  · exact hT.mdifferentiableAt_chart (Spanning.hasDerivAt_columnAngle _).differentiableAt
      (differentiableAt_const _)

theorem IsLoopCoords.injOn_loopColumn :
    InjOn (loopColumn T) {p | p.2.2 ∈ Ioo (-2 : ℝ) 3} := by
  intro p hp q hq h
  have := hT.injOn_chart (φ := columnAngle) (ρ := fun _ => 1) (I := Ioo (-2) 3)
    (Spanning.strictMono_columnAngle.strictMonoOn _) (fun _ _ => one_ne_zero)
    (fun s hs t ht => by
      simp only [columnAngle]
      nlinarith [Real.pi_pos, hs.2, ht.1])
    (show (p.1, 2 * p.2.1, p.2.2).2.2 ∈ Ioo (-2 : ℝ) 3 from hp)
    (show (q.1, 2 * q.2.1, q.2.2).2.2 ∈ Ioo (-2 : ℝ) 3 from hq) h
  simp only [Prod.mk.injEq, mul_eq_mul_left_iff, two_ne_zero, or_false] at this
  exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)

end Charts

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **Colours of a loop.** -/
theorem IsLoopCoords.exists_colours (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {S : DecoratedSurface C}
    {B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
    {T : ℝ × ℝ × ℝ → B.carrier} (hT : IsLoopCoords B.orientation T) {G : C} (p : C × Bool)
    {J : Type} [Fintype J] (a : J → C) (f : ∀ i, G ⟶ a i) (g : ∀ i, a i ⟶ G)
    (hgf : ∀ i, g i ≫ f i = 𝟙 (a i)) (c : J → k) (R : BordismFigure C B.carrier)
    (hR₁ : ∀ z ∈ R.1, z.1 ∉ loopColumn T '' columnSlab ∧ z.1 ∉ loopSlide T '' columnSlab)
    (hR₂ : ∀ w ∈ R.2, ∀ q, w.1 q ∉ loopColumn T '' column ∧ w.1 q ∉ loopSlide T '' column)
    (n : ℤ) (hM : ∀ x : C, ∃ M : CobordismGraph (S := DecoratedSurface.empty) (S' := S) B,
      M.figure = R ⊔ loopStrand T p ⊔ (loopArc T (x, true) univ, ∅)) :
    ∃ (V : CobordismGraph (S := DecoratedSurface.empty) (S' := S) B)
      (M : J → CobordismGraph (S := DecoratedSurface.empty) (S' := S) B),
      V.figure = R ⊔ (loopArc T (G, true) outArc, ∅) ⊔ Figure.image (𝓡∂ (2 + 1)) (loopColumn T)
        (columnFigure (RibbonDiagramB.coupon
          (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
          (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
          ((∑ i, c i • (f i ≫ g i)) ⊗ₘ 𝟙 (RibbonDiagramB.signedObj p)))) ∧
      (∀ i, (M i).figure = R ⊔ loopStrand T p ⊔ (loopArc T (a i, true) univ, ∅)) ∧
      fillingVector Z.map Z.unit ⟨B, V, n⟩ =
        ∑ i, c i • fillingVector Z.map Z.unit ⟨B, M i, n⟩ := by
  have hrefl : CGP.IsBordismEquiv B B (Diffeomorph.refl _ _ _) :=
    ⟨fun x => B.orientation.preservesAt_id x, ⟨1, one_pos, fun _ _ => rfl⟩,
      ⟨1, one_pos, fun _ _ => rfl⟩⟩
  choose M hMfig using fun x => hM x
  set row : FreeMonoidalCategory (C × Bool) :=
    FreeMonoidalCategory.tensor (.of (G, true)) (.of p) with hrow
  set E : Option J → RibbonDiagramB C row row := fun o => o.elim
    (RibbonDiagramB.coupon row row
      ((∑ i, c i • (f i ≫ g i)) ⊗ₘ 𝟙 (RibbonDiagramB.signedObj p)))
    fun i => (columnPair (f i) (g i)).tensor (RibbonDiagramB.id (.of p))
  -- the family in the column
  have hstart : Spanning.IsCubeFamilyIn
      (fun _ : Unit => (⟨B, M G, n⟩ : DecoratedCobordism DecoratedSurface.empty S))
      (fun _ => RibbonDiagramB.id row) B (loopColumn T) {q | q.2.2 ∈ Ioo (-2 : ℝ) 3}
      (R ⊔ (loopArc T (G, true) outArc, ∅)) n :=
    { isOpen := isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
      column_subset := fun q hq => ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      contMDiffOn := hT.contMDiff_loopColumn.contMDiffOn
      injOn := hT.injOn_loopColumn
      preservesAt := fun q _ => hT.preservesAt_loopColumn q
      rest_ribbons := fun z hz => hz.elim (fun h => (hR₁ z h).1) (hT.outArc_notMem _ z)
      rest_coupons := fun w hw => hw.elim (fun h q => (hR₂ w h q).1) fun h => h.elim
      member := fun _ => ⟨Diffeomorph.refl _ _ _, hrefl, rfl,
        (BordismFigure.map_id_eq _).trans ((hMfig G).trans (by
          rw [hrow, sup_assoc R (loopArc T (G, true) outArc, ∅), hT.outArc_sup_column, sup_assoc]
          refine congrArg (R ⊔ ·) (Prod.ext (union_comm _ _) (empty_union _)))) ⟩ }
  obtain ⟨W, hW, -⟩ := Spanning.exists_isCubeFamilyIn_of_row hstart E
  choose ψ hψ hn hfig using fun o => hW.member (some o)
  let V : Option J → CobordismGraph (S := DecoratedSurface.empty) (S' := S) B :=
    fun o => (W o).graph.map (ψ o) (hψ o)
  have hVfig : ∀ o, (V o).figure = R ⊔ (loopArc T (G, true) outArc, ∅) ⊔
      Figure.image (𝓡∂ (2 + 1)) (loopColumn T) (columnFigure (E o)) := fun o =>
    ((W o).graph.figure_map (ψ o) (hψ o)).trans (hfig o)
  have hfam : Spanning.IsCubeFamily
      (fun o => (⟨B, V o, n⟩ : DecoratedCobordism DecoratedSurface.empty S)) E :=
    ⟨B, _, _, _, n, hstart.isOpen, hstart.column_subset, hstart.contMDiffOn, hstart.injOn,
      hstart.preservesAt, hstart.rest_ribbons, hstart.rest_coupons, fun o =>
        ⟨Diffeomorph.refl _ _ _, hrefl, rfl, (BordismFigure.map_id_eq _).trans (hVfig o)⟩⟩
  refine ⟨V none, fun i => M (a i), hVfig none, fun i => hMfig (a i), ?_⟩
  -- the coupon is a combination of pairs
  have hsum : fillingVector Z.map Z.unit ⟨B, V none, n⟩ =
      ∑ i, c i • fillingVector Z.map Z.unit ⟨B, V (some i), n⟩ := by
    have h := Z.sum_smul_vector_eq_zero_of_eval hθ hD
      (fun o : Option J => o.elim (1 : k) fun i => -c i) ?_ hfam
    · simpa [Fintype.sum_option, add_neg_eq_zero] using h
    rw [Fintype.sum_option]
    change (1 : k) • (show G ⊗ RibbonDiagramB.signedObj p ⟶ G ⊗ RibbonDiagramB.signedObj p from
        (∑ i, c i • (f i ≫ g i)) ⊗ₘ 𝟙 (RibbonDiagramB.signedObj p)) +
      ∑ i, (-c i) • (((((f i ≫ 𝟙 (a i)) ≫ 𝟙 (a i)) ≫ 𝟙 (a i)) ≫
          𝟙 (a i) ≫ 𝟙 (a i) ≫ 𝟙 (a i) ≫ g i) ⊗ₘ 𝟙 (RibbonDiagramB.signedObj p)) = 0
    simp only [one_smul, neg_smul, Category.comp_id, Category.id_comp, tensorHom_id,
      Finset.sum_neg_distrib, add_neg_eq_zero, sum_whiskerRight, MonoidalLinear.smul_whiskerRight]
  -- each pair slides round the loop
  have hone : ∀ i, fillingVector Z.map Z.unit ⟨B, V (some i), n⟩ =
      fillingVector Z.map Z.unit ⟨B, M (a i), n⟩ := fun i => by
    refine Z.vector_eq_of_eval_eq hθ hD
      (E := ![slidePair (f i) (g i), RibbonDiagramB.id (.of (a i, true))]) ?_
      (W := ![⟨B, V (some i), n⟩, ⟨B, M (a i), n⟩]) ⟨B, loopSlide T, {q | q.2.2 ∈ slideDomain},
        R ⊔ loopStrand T p ⊔ (loopArc T (a i, true) midArc, ∅), n, ?_⟩
    · change (((g i ≫ 𝟙 G) ≫ 𝟙 G ≫ f i) : a i ⟶ a i) = 𝟙 (a i)
      simp only [Category.comp_id, Category.id_comp, hgf]
    · have h := hT.isCubeFamilyIn (φ := slideAngle) (ρ := fun _ => 1) (S := DecoratedSurface.empty)
        (S' := S) (I := slideDomain) isOpen_Ioo
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        Spanning.contDiff_slideAngle.contDiffOn contDiffOn_const
        (fun t _ => Spanning.hasDerivAt_slideAngle t)
        (Spanning.strictMono_slideAngle.strictMonoOn _) (fun _ _ => one_ne_zero)
        (fun _ hs _ ht => Spanning.slideAngle_sub_lt hs ht) ![V (some i), M (a i)] n
        ![slidePair (f i) (g i), RibbonDiagramB.id (.of (a i, true))]
        (rest := R ⊔ loopStrand T p ⊔ (loopArc T (a i, true) midArc, ∅)) ?_ ?_ ?_
      · convert h using 1
        · funext j
          fin_cases j <;> rfl
        all_goals rfl
      · rintro z ((h | h) | h)
        exacts [(hR₁ z h).2, hT.strand_notMem p z h, hT.midArc_notMem _ z h]
      · rintro w ((h | h) | h) q
        exacts [(hR₂ w h q).2, h.elim, h.elim]
      · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · refine (hVfig (some i)).trans ?_
          show R ⊔ _ ⊔ _ = R ⊔ loopStrand T p ⊔ _ ⊔ Figure.image _ (loopSlide T) _
          rw [show E (some i) = (columnPair (f i) (g i)).tensor (RibbonDiagramB.id (.of p))
              from rfl,
            hT.image_loopColumn, sup_assoc R,
            ← sup_assoc (a := ((loopArc T (G, true) outArc, ∅) : BordismFigure C B.carrier)),
            hT.slideFigure_eq, sup_comm _ ((_, ∅) : BordismFigure C B.carrier), ← sup_assoc,
            ← sup_assoc]
          rfl
        · refine (hMfig (a i)).trans ?_
          show R ⊔ _ ⊔ _ = R ⊔ loopStrand T p ⊔ _ ⊔ Figure.image _ (loopSlide T) _
          rw [← hT.midArc_sup_slide (a i)]
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, sup_assoc]
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ => by rw [hone i]

end DefectTQFT.RT

end
