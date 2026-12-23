/-
Surgery along a tube read as colours of the new core.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.LoopColours
import Canon.DefectTQFT.Proofs.RT.Surgery.TubeTrade

/-!
# Surgery along a tube as colours of the new core

Let a surgery along a tube carry a graph off the core to a graph that shows a straight strand
beside the new core in the column of coordinates about it.  Then the vector of the old filling is
`D⁻¹` times the sum, with the dimensions as weights, of those of the carried graph with the new
core of each simple colour.

## Main results

* `DefectTQFT.RT.TubeSurgery.exists_colours`: the colours of the new core.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.Spanning RibbonGraphB Set Function
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.RT

namespace TubeSurgery

variable {S T : ClosedOrientedManifold 2} {W : BordismB S T} {τ : Circle × ℂ → W.carrier}
  (Sg : TubeSurgery W τ)

/-- The conjugation of the disc followed by its turn. -/
theorem exists_discTurnConj (a : ℝ) :
    ∃ Φ : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ),
      Sg.turnedTube a = Sg.newTube ∘ Φ :=
  ⟨{ toFun := fun q => (q.1, Circle.exp a * (starRingEnd ℂ) q.2)
     invFun := fun q => (q.1, (starRingEnd ℂ) (Circle.exp (-a) * q.2))
     left_inv := fun q => Prod.ext rfl (by simp [Circle.exp_neg])
     right_inv := fun q => Prod.ext rfl (by simp [Circle.exp_neg])
     contMDiff_toFun := contMDiff_fst.prodMk
       ((contDiff_const.mul Complex.conjCLE.contDiff).contMDiff.comp contMDiff_snd)
     contMDiff_invFun := contMDiff_fst.prodMk
       ((Complex.conjCLE.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
         contMDiff_snd) }, rfl⟩

theorem isOpenEmbedding_turnedTube (a : ℝ) : Topology.IsOpenEmbedding (Sg.turnedTube a) := by
  obtain ⟨Φ, h⟩ := Sg.exists_discTurnConj a
  rw [h]
  exact Sg.isOpenEmbedding_newTube.comp Φ.toHomeomorph.isOpenEmbedding

theorem isLocalDiffeomorph_turnedTube (a : ℝ) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ (Sg.turnedTube a) := by
  obtain ⟨Φ, h⟩ := Sg.exists_discTurnConj a
  rw [h]
  exact fun q => (Φ.isLocalDiffeomorph q).comp _ _ (Sg.isLocalDiffeomorph_newTube _)

theorem preservesAt_turnedTube (a : ℝ) (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      Sg.manifold.orientation
      (fun p : ℝ × ℝ × ℝ => Sg.turnedTube a (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)) p := by
  let y₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let y₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((Real.cos a • y₁ + Real.sin a • y₂).prod (Real.cos a • y₂ - Real.sin a • y₁))
  have e : (fun q : ℝ × ℝ × ℝ => Sg.turnedTube a (Circle.exp q.1, ⟨q.2.1, q.2.2⟩)) =
      (fun q : ℝ × ℝ × ℝ => Sg.newTube (Circle.exp q.1, ⟨q.2.1, -q.2.2⟩)) ∘ A := funext fun q => by
    refine congrArg Sg.newTube (Prod.ext rfl ?_)
    simp [A, y₁, y₂, Circle.coe_exp, Complex.ext_iff, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  rw [e]
  refine (Sg.preservesAt_newTube (A p)).comp (preservesAt_space_of_det3_pos ?_)
    ?_ A.differentiableAt.mdifferentiableAt
  swap
  · have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (⟨q.2.1, -q.2.2⟩ : ℂ) := by
      rw [show (fun q : ℝ × ℝ × ℝ => (⟨q.2.1, -q.2.2⟩ : ℂ)) =
          fun q => Complex.equivRealProdCLM.symm (q.2.1, -q.2.2) from
        funext fun q => Complex.ext (by simp) (by simp)]
      exact Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)
    exact (Sg.isLocalDiffeomorph_newTube.contMDiff.comp ((contMDiff_circleExp.comp
      (contDiff_fst : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1).contMDiff).prodMk
        h.contMDiff)).mdifferentiableAt (by simp)
  rw [A.fderiv]
  simp [A, y₁, y₂, det3]
  nlinarith [Real.sin_sq_add_cos_sq a]

end TubeSurgery

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [Fintype (TensorCat.SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
  {D : k}

/-- **Surgery along a tube as colours of the new core.**  The colours are any representatives `r`
of the simple classes. -/
theorem TubeSurgery.exists_colours (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {G : C}
    (π : ∀ a : TensorCat.SimpleClass C, G ⟶ a.out) (ι : ∀ a : TensorCat.SimpleClass C, a.out ⟶ G)
    (hιπ : ∀ a, ι a ≫ π a = 𝟙 _) (r : TensorCat.SimpleClass C → C) (er : ∀ a, a.out ≅ r a)
    {p : C × Bool} {S : DecoratedSurface C}
    {W : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
    {τ : Circle × ℂ → W.carrier} (he : Topology.IsOpenEmbedding τ)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ τ)
    (hint : ∀ q, (𝓡∂ (2 + 1)).IsInteriorPoint (τ q)) (Sg : TubeSurgery W τ)
    (hax : Canon.relationPreimage (Sg.manifold.toOther.exteriorRelation
          Sg.isSurgery.gluing.link.isEmbeddedTubeFamily Sg.isSurgery.range_subset)
          S.toExtendedSurface.toOther.lagrangian =
        LinearMap.ker (LinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) ∨
      Canon.relationPreimage (Sg.manifold.toOther.exteriorRelation
          Sg.isSurgery.gluing.link.isEmbeddedTubeFamily Sg.isSurgery.range_subset)
          S.toExtendedSurface.toOther.lagrangian =
        LinearMap.ker (LinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)))
    {T : ℝ × ℝ × ℝ → Sg.manifold.carrier} (hT : IsLoopCoords Sg.manifold.orientation T) {a : ℝ}
    (hTa : ∀ x : C, coreFigure (Sg.turnedTube a) x = (loopArc T (x, true) univ, ∅)) (n : ℤ)
    (T₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) W)
    (hT₀ : Disjoint (Canon.coreCircle τ) T₀.support) {R : BordismFigure C Sg.manifold.carrier}
    (hfig : T₀.figure.map Sg.carry = R ⊔ loopStrand T p)
    (hR₁ : ∀ z ∈ R.1, z.1 ∉ loopColumn T '' columnSlab ∧ z.1 ∉ loopSlide T '' columnSlab)
    (hR₂ : ∀ w ∈ R.2, ∀ q, w.1 q ∉ loopColumn T '' column ∧ w.1 q ∉ loopSlide T '' column) :
    ∃ M : TensorCat.SimpleClass C →
        CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) Sg.manifold,
      (∀ c, (M c).figure = R ⊔ loopStrand T p ⊔ (loopArc T (r c, true) univ, ∅)) ∧
      fillingVector Z.map Z.unit (⟨W, T₀, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
        D⁻¹ • ∑ c, TensorCat.ribbonScalarDim k θ c.out • fillingVector Z.map Z.unit
          (⟨Sg.manifold, M c, n⟩ : DecoratedCobordism DecoratedSurface.empty S) := by
  -- the carried graph with the new core of any colour
  have hgraph : ∀ x : C,
      ∃ M : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S)
        Sg.manifold, M.figure = R ⊔ loopStrand T p ⊔ (loopArc T (x, true) univ, ∅) := fun x => by
    obtain ⟨M, hM⟩ := Sg.exists_graph_sup_core T₀ hT₀ (Sg.isOpenEmbedding_turnedTube a)
      (Sg.isLocalDiffeomorph_turnedTube a) (Sg.preservesAt_turnedTube a)
      (Sg.coreCircle_turnedTube a) x
    exact ⟨M, by rw [hM, hfig, hTa]⟩
  let e := (Fintype.equivFin (TensorCat.SimpleClass C)).symm
  obtain ⟨Γ, M, hΓ, hM, hvec⟩ := hT.exists_colours hθ hD Z p (fun i => r (e i))
    (fun i => π (e i) ≫ (er (e i)).hom) (fun i => (er (e i)).inv ≫ ι (e i))
    (fun i => by simp [reassoc_of% hιπ (e i)])
    (fun i => TensorCat.ribbonScalarDim k θ (e i).out) R hR₁ hR₂ n hgraph
  refine ⟨fun c => M (e.symm c), fun c => by simpa using hM (e.symm c), ?_⟩
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [← hvec]
  refine Sg.vector_eq_smul hθ hD Z π ι hιπ (p := p) he hl hint hax a n T₀ hT₀ Γ
    (χ := loopColumn T) (U := {q | q.2.2 ∈ Ioo (-2 : ℝ) 3})
    (rest := R ⊔ (loopArc T (G, true) outArc, ∅))
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))
    (fun q hq => ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
    hT.contMDiff_loopColumn.contMDiffOn hT.injOn_loopColumn
    (fun q _ => hT.preservesAt_loopColumn q)
    (fun z hz => hz.elim (fun h => (hR₁ z h).1) (hT.outArc_notMem _ z))
    (fun w hw => hw.elim (fun h q => (hR₂ w h q).1) fun h => h.elim) ?_ ?_ ?_
  · -- the core is the loop
    have hcore : ∀ y, y ∈ Canon.coreCircle Sg.newTube ↔ ∃ θ' : ℝ, T (θ', 0, 0) = y := fun y => by
      rw [← Sg.coreCircle_turnedTube a]
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨s, rfl⟩ := Circle.exp_surjective z
        have hs : Canon.Link.tubeCover (s / (2 * Real.pi), 0) = (Circle.exp s, (0 : ℂ)) :=
          Prod.ext (congrArg Circle.exp
            (mul_div_cancel₀ s (mul_ne_zero two_ne_zero Real.pi_ne_zero))) rfl
        have hm : Sg.turnedTube a (Circle.exp s, 0) ∈
            Sigma.fst '' (coreFigure (Sg.turnedTube a) G).1 :=
          ⟨_, ⟨_, 1, one_pos, 1, one_pos, 0, rfl⟩, congrArg (Sg.turnedTube a) hs⟩
        rw [hTa G] at hm
        obtain ⟨_, ⟨θ', -, _, -, _, -, _, rfl⟩, h⟩ := hm
        exact ⟨θ', h⟩
      · rintro ⟨θ', rfl⟩
        refine fst_mem_of_mem_coreFigure (Sg.turnedTube a) G
          (z := ⟨T (θ', 0, 0), (1 * outward true) • loopTangent T θ',
            (1 : ℝ) • loopNormal T θ' + (0 : ℝ) • loopTangent T θ', G⟩) ?_
        rw [hTa G]
        exact ⟨θ', mem_univ _, 1, one_pos, 1, one_pos, 0, rfl⟩
    intro t _
    refine ⟨(hcore _).2 ⟨columnAngle t, by norm_num [loopColumn, loopMap]⟩,
      fun hm => ?_⟩
    obtain ⟨θ', h⟩ := (hcore _).1 hm
    have h2 := ((hT.eq_iff _ _).1 h).2
    simp [loopMap] at h2
    norm_num at h2
  · rw [hfig, hTa, sup_assoc R (loopArc T (G, true) outArc, ∅), hT.outArc_sup_column, sup_assoc]
    exact congrArg (R ⊔ ·) (Prod.ext (union_comm _ _) (empty_union _))
  · have hsum : (∑ i, TensorCat.ribbonScalarDim k θ (e i).out •
          ((π (e i) ≫ (er (e i)).hom) ≫ (er (e i)).inv ≫ ι (e i))) =
        ∑ c, TensorCat.ribbonScalarDim k θ c.out • (π c ≫ ι c) :=
      (Finset.sum_congr rfl fun i _ => by simp).trans (e.sum_comp fun c =>
        TensorCat.ribbonScalarDim k θ c.out • (π c ≫ ι c))
    exact hΓ.trans (congrArg (fun f : G ⟶ G => R ⊔ (loopArc T (G, true) outArc, ∅) ⊔
      Figure.image (𝓡∂ (2 + 1)) (loopColumn T) (columnFigure (RibbonDiagramB.coupon
        (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
        (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
        (f ⊗ₘ 𝟙 (RibbonDiagramB.signedObj p))))) hsum)

end DefectTQFT.RT

end
