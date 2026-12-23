/-
The vectors of the two fillings of a trade with the Kirby colour.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.Trade
import Canon.DGGPR.Proofs.ClosedInvariant.TradeRead
import Canon.DefectTQFT.Proofs.FRS.ClosedSubstitution
import Canon.DefectTQFT.Proofs.RT.Existence
import Canon.DefectTQFT.Proofs.RT.Surgery.KirbyTrade
import Canon.DefectTQFT.Proofs.RT.Surgery.TradeShift
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Surgery on a loop of Kirby colour in a filling

In a Reshetikhin–Turaev theory of a modular category let a filling `W` be surgery along the core of
a tube in a filling `V`, whose graph shows beside one strand the coupon that puts the Kirby colour
on the core.  If the values of the classes from the Lagrangian form an axis and the weights agree,
the vector of `W` is `D⁻¹` times that of `V`.

## Main results

* `DefectTQFT.RT.closedValue_eq_extension`: numbers of connected admissible cobordisms.
* `DefectTQFT.RT.vector_eq_smul_of_trade`: surgery on a loop of Kirby colour.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.Spanning RibbonGraphB Set Function
open scoped Manifold ContDiff

noncomputable section

universe v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **Numbers of connected admissible cobordisms**: a theory has those of the invariant of the
universal construction of admissible cobordisms. -/
theorem closedValue_eq_extension (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (d : SurgeryData k θ)
    {Z' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hZ' : IsInvariantExtension θ d.hF d.Λ d.t D (TensorCat.gaussSum k θ (-1)) Z')
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : X.IsAdmissible) (hc : ConnectedSpace X.toBordismB.carrier) :
    closedValue Z.map Z.unit X = Z' X := by
  obtain ⟨Z₀, -, -, -, hconn, hagree, -⟩ := exists_closedValue hθ hD
  obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := hconn X hc
  obtain ⟨T', hT', hval'⟩ := Z.exists_closedValue_eq X hc
  obtain rfl := InManifold.ext_figure (hT'.trans hT.symm)
  rw [hval' z hz, ← hval z hz, hagree d Z' hZ' X hX]

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] in
/-- A connected closed cobordism with a point of a ribbon is admissible when all objects are
projective. -/
theorem isAdmissible_of_mem_figure
    (hproj : ∀ X : C, Projective X)
    (P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hc : ConnectedSpace P.toBordismB.carrier) {z} (hz : z ∈ P.graph.figure.1) :
    P.IsAdmissible :=
  P.isAdmissible_iff.2 fun x _ =>
    ⟨z, hz, (PreconnectedSpace.connectedComponent_eq_univ x).symm ▸ mem_univ _, hproj _⟩

variable [Fintype (TensorCat.SimpleClass C)]

/-- **Surgery on a loop of Kirby colour in a filling.** -/
theorem vector_eq_smul_of_trade (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {G : C}
    (π : ∀ a : TensorCat.SimpleClass C, G ⟶ a.out) (ι : ∀ a : TensorCat.SimpleClass C, a.out ⟶ G)
    (hιπ : ∀ a, ι a ≫ π a = 𝟙 _) {p : C × Bool} {S : DecoratedSurface C}
    {V W : DecoratedCobordism DecoratedSurface.empty S}
    {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
    {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
    {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
    {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}
    (h : IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
      ((∑ a : TensorCat.SimpleClass C, TensorCat.ribbonScalarDim k θ a.out • (π a ≫ ι a)) ⊗ₘ
        𝟙 (RibbonDiagramB.signedObj p)) G V W τ σ ψ χ U graph rest)
    (hleft : ∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
      χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0))
    (hax : Canon.relationPreimage (V.toBordismB.toOther.exteriorRelation
          h.surgery.gluing.link.isEmbeddedTubeFamily h.surgery.range_subset)
          S.toExtendedSurface.toOther.lagrangian =
        LinearMap.ker (LinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) ∨
      Canon.relationPreimage (V.toBordismB.toOther.exteriorRelation
          h.surgery.gluing.link.isEmbeddedTubeFamily h.surgery.range_subset)
          S.toExtendedSurface.toOther.lagrangian =
        LinearMap.ker (LinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)))
    (hw : W.weight = V.weight) :
    fillingVector Z.map Z.unit W = D⁻¹ • fillingVector Z.map Z.unit V := by
  have : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  obtain ⟨d⟩ := nonempty_surgeryData k hθ
  obtain ⟨Z₀, hZ₀, -⟩ := exists_isGraphTQFT_rank hθ d hD
  have hproj := d.projective
  obtain ⟨hbox, box, hh, hf, harrow⟩ := exists_kirbyBox (k := k) hθ.1.2 d.hF
    (fun a : TensorCat.SimpleClass C => a.out) (fun a => TensorCat.ribbonScalarDim k θ a.out)
    π ι hιπ p
  rw [← sub_eq_zero]
  refine Z.eq_zero_of_forall_value _ fun N => ?_
  obtain ⟨V', hgV⟩ := DecoratedCobordism.exists_isGluing V N
  obtain ⟨W', hgW⟩ := DecoratedCobordism.exists_isGluing W N
  simp only [map_sub, map_smul, smul_eq_mul, ← Z.vector_of_isGluing hgV,
    ← Z.vector_of_isGluing hgW, sub_eq_zero]
  obtain ⟨j₁, j₂, σ', ψ', graph', rest', hg, h'⟩ := h.exists_glue_right hgV hgW
  have hcore : Canon.coreCircle (fun q => j₁ (τ 0 q)) = j₁ '' Canon.coreCircle (τ 0) := by
    rw [Canon.coreCircle, Canon.coreCircle, ← range_comp]
    rfl
  have hleft' : ∀ t ∈ Ioo (-1 : ℝ) 2,
      (j₁ ∘ χ) (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (fun q => j₁ (τ 0 q)) ∧
      (j₁ ∘ χ) (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (fun q => j₁ (τ 0 q)) := fun t ht => by
    simpa only [comp_apply, hcore, hg.injective_left.mem_set_image] using hleft t ht
  have hcol : ((1 / 2 : ℝ), (1 / 4 : ℝ), (0 : ℝ)) ∈ column := by
    simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]
    norm_num
  obtain ⟨P, P', Q, j, jQ, j', τ₀, σ₀, ψ₀, χ₀, U₀, graph₀, rest₀, h₀, hjτ, hjχ, hc, hc', hP, hQ,
    hcompl, hP', hQ', hcompl', hwP, hwP', hwQ⟩ := h'.exists_parts (by
      obtain ⟨c, hc⟩ := (hleft' 0 ⟨by norm_num, by norm_num⟩).1
      exact ⟨_, mem_image_of_mem _ hcol, _, hc⟩)
  have hleft₀ : ∀ t ∈ Ioo (-1 : ℝ) 2, χ₀ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ₀ 0) ∧
      χ₀ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ₀ 0) := by
    have hj : Canon.coreCircle (fun q => j₁ (τ 0 q)) = j '' Canon.coreCircle (τ₀ 0) := by
      rw [Canon.coreCircle, Canon.coreCircle, ← range_comp]
      exact congrArg range (funext fun c => (hjτ 0 _).symm)
    intro t ht
    have hm : ∀ b ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), b, t) ∈ column := fun b hb => by
      simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]
      exact ⟨⟨⟨by norm_num, by norm_num⟩, hb.1, hb.2⟩, ht.1.le, ht.2.le⟩
    have := hleft' t ht
    rwa [← hjχ _ (hm _ ⟨by norm_num, by norm_num⟩), ← hjχ _ (hm _ ⟨by norm_num, by norm_num⟩),
      hj, hP.injective.mem_set_image, hP.injective.mem_set_image] at this
  have hVa : P.IsAdmissible := by
    exact isAdmissible_of_mem_figure hproj P hc ((congrArg Prod.fst h₀.figure_eq).ge
      (Or.inr (mem_image_of_mem _ ((columnFigure_coupon_fst (G, true) p _).2
        ⟨false, 0, legBase false, ⟨by norm_num [legBase], by norm_num [legBase]⟩, 1, one_pos, 1,
          one_pos, 0, rfl⟩))))
  have hWa : P'.IsAdmissible := by
    let z₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
      ((1 / 2, rowPlace 1, 0), (0, 0, 1 * outward p.2), (1, 0, 0), p.1)
    have hz₀ : z₀ ∈ (columnFigure (RibbonDiagramB.id
        (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)))).1 :=
      (mem_columnFigure_id_pair_iff (G, true) p).2
        ⟨1, 0, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    rcases (congrArg Prod.fst h₀.graph_core).ge (Or.inr (mem_image_of_mem _ hz₀)) with hz | hz
    · exact isAdmissible_of_mem_figure hproj P' hc'
        ((congrArg Prod.fst h₀.graph_map).le (mem_image_of_mem _ hz))
    · exact absurd (fst_mem_of_mem_coreFigure _ _ hz)
        (by simpa [z₀, rowPlace] using (hleft₀ 0 ⟨by norm_num, by norm_num⟩).2)
  obtain ⟨M, fV, hV⟩ := exists_closedModel P.toBordismB
  have hD0 : D ^ 2 = TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) := hD.trans d.hd.symm
  have hne := d.hd ▸ d.hd0
  have read := hZ₀.reading_of_trade d.hC d.h1 d.hθ d.hu d.hm d.hε d.hθF d.hΛ d.hΛi d.hdp d.hdm
    hne hD0 d.ht (hproj _) (d.kirby.symm ▸ hh) hf harrow h₀ hleft₀ hVa M fV hV
  obtain ⟨hθ₀, l, A, hA, hvals, hval⟩ := hZ₀.eq_mul_of_reading d.hC d.h1 d.hθ d.hu d.hm d.hε d.hθF
    d.hΛ d.hΛi d.hdp d.hdm hne hD0 d.ht h₀ hWa M fV hV read
  have hwt := weight_gluing_eq_of_axis h.surgery hax hgV hgW hg (fun x => j (fV.symm x))
    (hP.isLocalDiffeomorph.contMDiff.continuous.comp fV.symm.continuous)
    (hP.injective.comp fV.symm.injective) (fun i => fV ∘ τ₀ i) hθ₀
    (fun i q => (congrArg j (fV.symm_apply_apply _)).trans (hjτ i q)) A hA hvals
  have hexp : P'.weight - P.weight -
      (Canon.IntegralForm.signature A - Canon.IntegralForm.signature A.toBlocks₁₁) = 0 := by
    rw [hwP, hwP', hwt, hw]
    ring
  rw [hexp, zpow_zero, mul_one] at hval
  have hmul : ∀ (X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty), X.IsGluing Q X' → closedValue Z.map Z.unit X' =
        closedValue Z.map Z.unit X * closedValue Z.map Z.unit Q :=
    fun X X' hX => Z.closedValue_of_isGluing hX
  show closedValue Z.map Z.unit W' = D⁻¹ * closedValue Z.map Z.unit V'
  rw [hmul P V' (DecoratedCobordism.isGluing_of_isPart hP hQ hcompl (by omega)),
    hmul P' W' (DecoratedCobordism.isGluing_of_isPart hP' hQ' hcompl' (by omega)),
    closedValue_eq_extension hθ hD Z d hZ₀ P hVa hc,
    closedValue_eq_extension hθ hD Z d hZ₀ P' hWa hc', hval]
  ring

end DefectTQFT.RT

end
