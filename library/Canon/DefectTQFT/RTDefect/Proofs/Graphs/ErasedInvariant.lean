/-
The surgery invariant of a graph without its invisible parts.
-/
import Canon.Bridge.Proofs.CGP.Graph.Recolour
import Canon.DefectTQFT.Proofs.RT.Recolour.Invariant
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.Erasure.Diagram
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.Erasure.Expression

/-!
# The invariant does not see invisible parts

Let a graph in a connected closed manifold be coloured by tagged objects of a modular category,
with a pure figure.  A surgery presentation of it gives one of the graph without its invisible
parts, and every family of colours of the surgery link gives the two drawings one value.  So the
graph with the tags forgotten and the erased graph have one invariant.

## Main results

* `FieldTheoryResults.RTDefect.exists_isGraphInvariant_forget_erase`: the common invariant.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Metric
open DefectTQFT.RT
open FieldTheoryResults.RTDefect.Tagged (forget eraseFigure eraseSpace IsPureFigure IsPureSpace
  IsPureColouring)
open LatticeConjectures.Skein (mapGraph mapDiagram mapPt)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [BraidedCategory C] [RigidCategory C] in
/-- No point of the empty boundary stays. -/
theorem pts_empty_eq : (Boundary.empty : Boundary C).pts =
    mapPt forget '' {a ∈ (Boundary.empty : Boundary (Tagged C)).pts | a.2.2.1.visible = true} :=
  (image_eq_empty.2 (eq_empty_of_forall_notMem fun _ h => h.1.elim)).symm

omit [Preadditive C] in
/-- A pure closed diagram and its erasure are presented by an expression and by its erasure. -/
theorem exists_isPresentedBy_erase {Λ : Diagram (Boundary.empty : Boundary (Tagged C))
    Boundary.empty} (h : IsPureColouring Λ.colouring) :
    ∃ E, Λ.IsPresentedBy E ∧
      (Tagged.eraseDiagram Λ h pts_empty_eq pts_empty_eq).IsPresentedBy (Tagged.eraseExpression E) ∧
      RibbonDiagramB.eval θ (Tagged.eraseExpression E) =
        Tagged.toHom (RibbonDiagramB.eval (Tagged.twist θ) E) := by
  obtain ⟨E, D, hD, hdef⟩ := Λ.exists_isPresentedBy_expression
  have hD' := (Tagged.isDeformableTo_eraseDiagram pts_empty_eq pts_empty_eq hdef).1.2 h
  have hE : IsPureSpace E.figure := hD ▸ Tagged.isPureSpace_of_isPureColouring D hD'
  refine ⟨E, ⟨D, hD, hdef⟩, ⟨Tagged.eraseDiagram D hD' pts_empty_eq pts_empty_eq, ?_,
    (Tagged.isDeformableTo_eraseDiagram pts_empty_eq pts_empty_eq hdef).2 hD' h⟩, ?_⟩
  · exact (Tagged.figure_eraseDiagram _ _ D hD').trans
      ((congrArg eraseSpace hD).trans (Tagged.figure_eraseExpression E hE).symm)
  · exact (Category.id_comp _).symm.trans
      ((Tagged.eval_eraseExpression θ E hE).trans (Category.comp_id _))

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The invariant does not see invisible parts.** -/
theorem exists_isGraphInvariant_forget_erase (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (T : InManifold (Tagged C) o)
    (hT : IsPureFigure T.figure) (T' : InManifold C o)
    (hT' : T'.figure = eraseFigure T.figure) :
    ∃ z, ReshetikhinTuraev.IsGraphInvariant k θ D
        (mapGraph Tagged.isStrictOnObjects_forget T) 0 z ∧
      ReshetikhinTuraev.IsGraphInvariant k θ D T' 0 z := by
  classical
  obtain ⟨m, L, Tb, φ, Λ, κ, hΛ⟩ := CGP.exists_isSurgeryPresentation T
  obtain ⟨hφ, hκ, hann, hfig⟩ := id hΛ
  obtain ⟨hfin, -⟩ := hθ.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  have hann' : ∀ i, Λ.graph.annular (κ i) = true := fun i => (hann i).1
  have hmeet : ∀ r i t, κ i ≠ r → Λ.strand r 0 ≠ Λ.strand (κ i) t := fun r i t hr h => by
    have hper := (Λ.annular_periodic (κ i) (hann' i)).1.sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at hper
    exact hr (Λ.strand_injective r (κ i) 0 _ (left_mem_Icc.2 zero_le_one)
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ (h.trans hper.symm)).1.symm
  let Λc : (Fin m → C) → Diagram (Boundary.empty : Boundary (Tagged C)) Boundary.empty :=
    fun V => Λ.recolourAnnuli hann' fun j => Tagged.ofVisible (V j)
  -- all colours off the link are those of the graph
  have hpure : ∀ V, IsPureColouring (Λc V).colouring := by
    intro V
    refine ⟨fun r => ?_, fun c => ?_⟩
    · by_cases hr : ∃ i, κ i = r
      · obtain ⟨i, rfl⟩ := hr
        show Tagged.IsTag (Λ.annuliColours κ _ (κ i))
        rw [Λ.annuliColours_apply hκ]
        rfl
      · push Not at hr
        show Tagged.IsTag (Λ.annuliColours κ _ r)
        rw [Λ.annuliColours_of_ne _ hr]
        obtain ⟨z, hz, hcol⟩ : ∃ z ∈ T.figure.1, z.2.2.2 = Λ.colouring.ribbon r := by
          refine ⟨_, (congrArg Prod.fst hfig).ge (mem_image_of_mem _
            (show (Λ.strand r 0, ((1 : ℝ) * outward (Λ.graph.dir r)) • deriv (Λ.strand r) 0,
                (1 : ℝ) • Λ.framing r 0 + (0 : ℝ) • deriv (Λ.strand r) 0, Λ.colouring.ribbon r) ∈
                {z ∈ Λ.figure.1 | ∀ i t, z.1 ≠ Λ.strand (κ i) t} from
              ⟨⟨r, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩,
                fun i t => hmeet r i t (hr i)⟩)), rfl⟩
        exact hcol ▸ hT.1 z hz
    · have hc : Arrow.mk ((Λc V).colouring.coupon c) = Arrow.mk (Λ.colouring.coupon c) :=
        Assembly.arrow_mk_eqToHom _ _ _
      have hw : (φ ∘ CGP.sphereChart ∘ unitSquare.domRestrict (Λ.plaque c),
          Arrow.mk (Λ.colouring.coupon c)) ∈ T.figure.2 :=
        (congrArg Prod.snd hfig).ge ⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩
      rw [hc]
      exact hT.2 _ hw
  -- the presentation of the erased graph
  let Λ₁ := Λc fun _ => 𝟙_ C
  have hvis : ∀ j, (Λ₁.colouring.ribbon (κ j)).visible = true := fun j => by
    show (Λ.annuliColours κ _ (κ j)).visible = true
    rw [Λ.annuliColours_apply hκ]
    rfl
  choose κ' hκ' using fun j => Tagged.exists_ribbonIdx_eq (K := Λ₁.colouring) (hvis j)
  let Λ' := Tagged.eraseDiagram Λ₁ (hpure fun _ => 𝟙_ C) pts_empty_eq pts_empty_eq
  have hstrand : ∀ j, Λ'.strand (κ' j) = Λ.strand (κ j) := fun j => congrArg Λ₁.strand (hκ' j)
  -- the figures off the link
  have hoff : ∀ V, {z ∈ (Λc V).figure.1 | ∀ i t, z.1 ≠ Λ.strand (κ i) t} =
      {z ∈ Λ.figure.1 | ∀ i t, z.1 ≠ Λ.strand (κ i) t} := by
    intro V
    rw [(Λ.figure_recolourAnnuli hκ hann' _).2]
    refine Set.ext fun z => ⟨fun ⟨⟨X, hX, hc⟩, hz⟩ => ⟨?_, hz⟩, fun ⟨hz, ho⟩ =>
      ⟨⟨z.2.2.2, hz, Or.inl ⟨fun i s _ => ho i s, rfl⟩⟩, ho⟩⟩
    rcases hc with ⟨-, rfl⟩ | ⟨i, s, -, e, -⟩
    · exact hX
    · exact absurd e (hz i s)
  have hΛ' : CGP.IsSurgeryPresentation Tb φ Λ' κ' T' := by
    refine ⟨hφ, fun i j e => hκ ?_, fun i => ?_, ?_⟩
    · rw [← hκ' i, ← hκ' j, e]
    · obtain ⟨-, hdir, ε, hε, hband⟩ := hann i
      refine ⟨?_, ?_, ε, hε, fun s c hc => ?_⟩
      · show Λ₁.graph.annular (Tagged.ribbonIdx _ (κ' i)) = true
        rw [hκ' i]
        exact hann' i
      · show Λ₁.graph.dir (Tagged.ribbonIdx _ (κ' i)) = true
        rw [hκ' i]
        exact hdir
      · show CGP.sphereChart (Λ₁.strand (Tagged.ribbonIdx _ (κ' i)) s +
          (c * ε) • Λ₁.framing (Tagged.ribbonIdx _ (κ' i)) s) = _
        rw [hκ' i]
        exact hband s c hc
    · rw [hT', hfig, Tagged.eraseFigure_image]
      refine congrArg _ (Prod.ext ?_ ?_)
      · refine Eq.trans ?_ (congrArg (fun S => {z ∈ S | ∀ i t, z.1 ≠ Λ'.strand (κ' i) t})
          (congrArg Prod.fst (Tagged.figure_eraseDiagram pts_empty_eq pts_empty_eq Λ₁ _))).symm
        rw [← hoff fun _ => 𝟙_ C]
        refine Set.ext fun z => ⟨?_, ?_⟩
        · rintro ⟨y, ⟨⟨hy, ho⟩, hv⟩, rfl⟩
          exact ⟨⟨y, ⟨hy, hv⟩, rfl⟩, fun i t => hstrand i ▸ ho i t⟩
        · rintro ⟨⟨y, ⟨hy, hv⟩, rfl⟩, ho⟩
          exact ⟨y, ⟨⟨hy, fun i t => hstrand i ▸ ho i t⟩, hv⟩, rfl⟩
      · refine Eq.trans ?_ (congrArg Prod.snd
          (Tagged.figure_eraseDiagram pts_empty_eq pts_empty_eq Λ₁ _)).symm
        exact congrArg (fun S => (eraseSpace ((∅, S) : Figure (Tagged C))).2)
          (Λ.figure_recolourAnnuli hκ hann' _).1.symm
  -- erasing the recoloured diagrams
  have hrec : ∀ V, Λ'.IsRecolouring κ' V
      (Tagged.eraseDiagram (Λc V) (hpure V) pts_empty_eq pts_empty_eq) := by
    intro V
    have h₁ := Λ.figure_recolourAnnuli hκ hann' fun j => Tagged.ofVisible (V j)
    have h₀ := Λ.figure_recolourAnnuli hκ hann' fun _ => Tagged.ofVisible (𝟙_ C)
    refine ⟨?_, ?_⟩
    · rw [Tagged.figure_eraseDiagram, Tagged.figure_eraseDiagram]
      exact congrArg (fun S => (eraseSpace ((∅, S) : Figure (Tagged C))).2) (h₁.1.trans h₀.1.symm)
    · rw [Tagged.figure_eraseDiagram, Tagged.figure_eraseDiagram]
      refine Set.ext fun z => ⟨?_, ?_⟩
      · rintro ⟨y, ⟨hy, hv⟩, rfl⟩
        obtain ⟨X, hX, hc⟩ := h₁.2.subset hy
        rcases hc with ⟨hne, he⟩ | ⟨i, s, hs, hp, he⟩
        · refine ⟨y.2.2.2.obj, ⟨y, ⟨h₀.2.ge ⟨X, hX, Or.inl ⟨hne, he⟩⟩, hv⟩, rfl⟩,
            Or.inl ⟨fun i s hs => hstrand i ▸ hne i s hs, rfl⟩⟩
        · refine ⟨𝟙_ C, ⟨(y.1, y.2.1, y.2.2.1, Tagged.ofVisible (𝟙_ C)),
            ⟨h₀.2.ge ⟨X, hX, Or.inr ⟨i, s, hs, hp, rfl⟩⟩, rfl⟩, rfl⟩,
            Or.inr ⟨i, s, hs, (hstrand i).symm ▸ hp, congrArg Tagged.obj he⟩⟩
      · obtain ⟨p, τ, ν, Y'⟩ := z
        rintro ⟨Y, ⟨y, ⟨hy, hv⟩, e⟩, hc⟩
        obtain ⟨X, hX, hc'⟩ := h₀.2.subset hy
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        rcases hc with ⟨hne, rfl⟩ | ⟨i, s, hs, hp, rfl⟩
        · rcases hc' with ⟨hne', he⟩ | ⟨i, s, hs, hp, -⟩
          · exact ⟨y, ⟨h₁.2.ge ⟨X, hX, Or.inl ⟨hne', he⟩⟩, hv⟩, rfl⟩
          · exact absurd ((hstrand i).symm ▸ hp) (hne i s hs)
        · exact ⟨(y.1, y.2.1, y.2.2.1, Tagged.ofVisible (V i)),
            ⟨h₁.2.ge ⟨X, hX, Or.inr ⟨i, s, hs, hstrand i ▸ hp, rfl⟩⟩, rfl⟩, rfl⟩
  choose G hG hG' hval using fun col : Fin m → TensorCat.SimpleClass C =>
    exists_isPresentedBy_erase (θ := θ) (hpure fun j => (col j).out)
  let R := Tagged.isRecolouring_forget θ
  let f : (Fin m → TensorCat.SimpleClass C) → k := fun col =>
    TensorCat.endScalar k (Tagged.toHom (RibbonDiagramB.eval (Tagged.twist θ) (G col)) :
      𝟙_ C ⟶ 𝟙_ C)
  have := hθ.1.1
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  have hf : ∀ col, (Tagged.toHom (RibbonDiagramB.eval (Tagged.twist θ) (G col)) :
      𝟙_ C ⟶ 𝟙_ C) = f col • 𝟙 (𝟙_ C) := fun col =>
    (TensorCat.endScalar_smul_id_eq hu _).symm
  let σ := ((L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1).map
    (Int.cast : ℤ → ℝ)).signature
  have hmod : TensorCat.IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X :=
    ⟨hθ, fun Y _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k Y⟩
  refine ⟨ReshetikhinTuraev.surgeryFactor k θ D σ m *
      ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) * f col,
    ⟨hmod, hD, inferInstance, m, L, Tb, φ, Recolour.closed R.toIsStrictOnObjects Λ, κ, f,
      Recolour.isSurgeryPresentation R.toIsStrictOnObjects hΛ
        (LatticeConjectures.Skein.figure_mapGraph _ T),
      fun col => ⟨Recolour.closed R.toIsStrictOnObjects (Λc fun j => (col j).out),
        mapDiagram R (G col),
        Recolour.isRecolouring R.toIsStrictOnObjects (Λ.figure_recolourAnnuli hκ hann' _) _ _,
        Recolour.isPresentedBy R (hG col), ?_⟩,
      by rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul]⟩,
    ⟨hmod, hD, inferInstance, m, L, Tb, φ, Λ', κ', f, hΛ',
      fun col => ⟨_, Tagged.eraseExpression (G col), hrec _, hG' col, (hval col).trans (hf col)⟩,
      by rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul]⟩⟩
  refine (LatticeConjectures.Skein.eval_mapDiagram R (G col)).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).trans (hf col)

end FieldTheoryResults.RTDefect

end
