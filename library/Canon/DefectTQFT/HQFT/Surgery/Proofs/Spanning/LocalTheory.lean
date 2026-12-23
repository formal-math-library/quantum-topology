/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.FRS.ClosedSubstitution
import Canon.DefectTQFT.Proofs.RT.Existence
import Canon.Homfly.GraphBasis.Proofs.Manifold.SpanTop
import Canon.Homfly.GraphBasis.Proofs.Theory.DiagramSubstitution
import Canon.TensorCat.Dominates

/-!
# A theory of a modular category is local

Every graph theory of a modular category allows substitution of expressions, and of diagrams
deformable to them, in a cube, and it has the law of the trade that undoes surgeries.  So the
graphs in one connected manifold span the space of its connected boundary.

## Main results

* `ShortProofs.SurgeryHQFT.isLocalTheory`, `ShortProofs.SurgeryHQFT.hasDiagramSubstitution`:
  substitution.
* `ShortProofs.SurgeryHQFT.exists_hasTradeLaw`: the law of the trade.
* `ShortProofs.SurgeryHQFT.span_manifoldVectors_eq_top`: one manifold spans.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Function
open SkeinStructure.GraphBasis DefectTQFT
open scoped Manifold ContDiff

noncomputable section

universe v

namespace ShortProofs.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)

include hθ hD in
/-- **A theory of a modular category allows substitution** of expressions in a cube. -/
theorem isLocalTheory : IsLocalTheory θ Z.obj Z.map Z.μ Z.unit :=
  ⟨Z.isGraphTQFT.1, Z.isGraphTQFT.2.1, fun c hsum _ _ h =>
    Z.sum_smul_vector_eq_zero_of_eval hθ hD c hsum h⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
include hθ in
/-- The simple objects of a modular category are a dominating family. -/
theorem dominates_out : TensorCat.Dominates k fun a : TensorCat.SimpleClass C => a.out := by
  have : TensorCat.IsFusion k C := hθ.1.1
  intro X Y f
  obtain ⟨d⟩ := TensorCat.nonempty_decomposition_out k (C := C) Y
  rw [← Category.comp_id f, ← d.total, Preadditive.comp_sum]
  exact sum_mem fun j _ => Submodule.subset_span ⟨_, f ≫ d.π j, d.ι j, (Category.assoc _ _ _).symm⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
include hθ in
/-- The loop of the unit colour has the value of the empty diagram. -/
theorem eval_loopExpr_unit : RibbonDiagramB.eval θ (loopExpr (𝟙_ C)) =
    RibbonDiagramB.eval θ (RibbonDiagramB.id
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) := by
  have h := hθ.1.2.1.app_unit
  have e := TensorCat.ribbonDim_unit θ h
  rw [TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_braiding_comp_evaluation, h, Category.id_comp,
    id_whiskerRight, Category.id_comp] at e
  simp only [loopExpr, RibbonDiagramB.eval_comp, RibbonDiagramB.eval_id,
    RibbonDiagramB.eval_crossing, RibbonDiagramB.eval_cap, RibbonDiagramB.eval_cup]
  erw [Category.comp_id, e]
  rfl

include hθ hD in
/-- **Substitution of deformable diagrams** in a theory of a modular category. -/
theorem hasDiagramSubstitution : HasDiagramSubstitution θ Z.map Z.unit := by
  have : TensorCat.IsFusion k C := hθ.1.1
  have hS : ∀ X : C, Simple X → IsSimpleObject k X := fun X =>
    (isSimpleObject_iff_simple_of_isSemisimple k X).2
  have huniq : HasUniqueInvariant k θ D := fun N _ T _ _ =>
    RT.eq_of_isPairDiffeomorphism hθ (f := Diffeomorph.refl (𝓡 3) N.carrier ∞) (T := T)
      ⟨fun p => N.orientation.preservesAt_id p, T.carries_id⟩
  intro ι _ X Y E F hF c hsum S W h
  cases isEmpty_or_nonempty ι
  · exact Finset.sum_eq_zero fun a _ => isEmptyElim a
  refine Z.eq_zero_of_forall_value _ fun N => ?_
  choose V hV using fun a => DecoratedCobordism.exists_isGluing (W a) N
  obtain ⟨P, Q, hP, hPQ⟩ := (h.glued_left hV).exists_parts
  have key : ∀ a, DefectTQFT.closedValue Z.map Z.unit (P a) =
      SkeinStructure.GraphBasis.closedValue k θ D (P a) := fun a => by
    obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ :=
      SkeinStructure.GraphBasis.exists_closedValue_eq hθ hS hD huniq (P a) (hPQ a).1
    obtain ⟨T', hT', hval'⟩ := Z.exists_closedValue_eq (P a) (hPQ a).1
    obtain rfl := InManifold.ext_figure (hT'.trans hT.symm)
    exact (hval' z hz).trans (hval z hz).symm
  calc Z.unit.inv.hom ((Z.map N).hom (∑ a, c a • DefectTQFT.fillingVector Z.map Z.unit (W a)))
      = (∑ a, c a * SkeinStructure.GraphBasis.closedValue k θ D (P a)) *
          DefectTQFT.closedValue Z.map Z.unit Q := by
        rw [map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, map_smul, ← Z.vector_of_isGluing (hV a), ← key, mul_assoc,
          ← Z.closedValue_of_isGluing (hPQ a).2]
        rfl
    _ = 0 := by
        rw [sum_mul_closedValue_eq_zero_of_connected hθ hS hD huniq hF hP (fun a => (hPQ a).1) c
          hsum, zero_mul]

omit [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] [Field k] [IsAlgClosed k] in
/-- The strands of a column keep their places beside a core under an injective map. -/
theorem beside_core_iff {X Y : Type*} {e : X → Y} (he : Injective e) {τ : Circle × ℂ → X}
    {τ' : Circle × ℂ → Y} (hτ : ∀ p, e (τ p) = τ' p) {χ : ℝ × ℝ × ℝ → X} {χ' : ℝ × ℝ × ℝ → Y}
    (hχ : ∀ p ∈ column, e (χ p) = χ' p) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    (χ' (1 / 2, 1 / 4, t) ∈ Canon.coreCircle τ' ∧ χ' (1 / 2, 3 / 4, t) ∉ Canon.coreCircle τ') ↔
      χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle τ ∧ χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle τ := by
  have hcol : ∀ b ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), b, t) ∈ column := fun b hb =>
    ⟨⟨⟨by norm_num, by norm_num⟩, hb⟩, ht.1.le, ht.2.le⟩
  have hcore : Canon.coreCircle τ' = e '' Canon.coreCircle τ := by
    rw [Canon.coreCircle, Canon.coreCircle, ← range_comp]
    exact congrArg range (funext fun c => (hτ _).symm)
  rw [← hχ _ (hcol _ ⟨by norm_num, by norm_num⟩), ← hχ _ (hcol _ ⟨by norm_num, by norm_num⟩),
    hcore, he.mem_set_image, he.mem_set_image]

include hθ hD in
/-- A theory has on connected admissible cobordisms the numbers of the invariant of the universal
construction. -/
theorem closedValue_eq_of_isInvariantExtension (d : RT.SurgeryData k θ)
    {Z' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hZ' : IsInvariantExtension θ d.hF d.Λ d.t D (TensorCat.gaussSum k θ (-1)) Z')
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : X.IsAdmissible) (hc : ConnectedSpace X.toBordismB.carrier) :
    closedValue Z.map Z.unit X = Z' X := by
  obtain ⟨Z₀, -, -, -, hconn, hagree, -⟩ := RT.exists_closedValue hθ hD
  obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := hconn X hc
  obtain ⟨T', hT', hval'⟩ := Z.exists_closedValue_eq X hc
  obtain rfl := InManifold.ext_figure (hT'.trans hT.symm)
  rw [hval' z hz, ← hval z hz, hagree d Z' hZ' X hX]

include hθ hD in
/-- **The law of the trade** in a theory of a modular category: beside every colour some coupon on
a core stands, up to a factor, for the surgery along its tube. -/
theorem exists_hasTradeLaw (A : C) : ∃ G : C, HasTradeLaw Z.map Z.unit G A := by
  have : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  obtain ⟨d⟩ := RT.nonempty_surgeryData k hθ
  obtain ⟨Z₀, hZ₀, -⟩ := RT.exists_isGraphTQFT_rank hθ d hD
  obtain ⟨G, -, -, hepi, -⟩ := Lyubashenko.Bichrome.exists_generator d.hC d.hF
  obtain ⟨f, c, δ, hlaw⟩ := hZ₀.exists_trade_law d.hC d.h1 d.hθ d.hu d.hm d.hε d.hθF d.hΛ d.hΛi
    d.hdp d.hdm (d.hd ▸ d.hd0) (hD.trans d.hd.symm) d.ht hepi (A, true) (d.projective A)
  refine ⟨G, f, fun {S} V W τ σ ψ χ U graph rest h hleft => ?_⟩
  obtain ⟨s, hs⟩ := exists_weight_gluing_shift V W h.surgery
  refine ⟨c * δ ^ s, sub_eq_zero.1 (Z.eq_zero_of_forall_value _ fun N => ?_)⟩
  obtain ⟨V', hgV⟩ := DecoratedCobordism.exists_isGluing V N
  obtain ⟨W', hgW⟩ := DecoratedCobordism.exists_isGluing W N
  -- the trade in one component of the closed cobordisms
  obtain ⟨j₁, j₂, σ', ψ', graph', rest', hg, h'⟩ := h.exists_glue_right hgV hgW
  have hleft' := fun t ht => (beside_core_iff (t := t) hg.injective_left (τ := τ 0) (χ := χ)
    (fun _ => rfl) (fun _ _ => rfl) ht).2 (hleft t ht)
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨P, P', Q, j, jQ, j', τ₀, σ₀, ψ₀, χ₀, U₀, graph₀, rest₀, h₀, hjτ, hjχ, hc, hc', hP, hQ,
    hcompl, hP', hQ', hcompl', hwP, hwP', hwQ⟩ := h'.exists_parts (by
      obtain ⟨c, hc⟩ := (hleft' 0 h0).1
      exact ⟨_, mem_image_of_mem _ ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
        h0.1.le, h0.2.le⟩, _, hc⟩)
  have hleft₀ := fun t ht => (beside_core_iff (t := t) hP.injective (hjτ 0) hjχ ht).1 (hleft' t ht)
  have hadm : ∀ {P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty} (_ : ConnectedSpace P.toBordismB.carrier) {z},
      z ∈ P.graph.figure.1 → P.IsAdmissible := fun {P} hc {z} hz => P.isAdmissible_iff.2 fun x _ =>
    ⟨z, hz, (PreconnectedSpace.connectedComponent_eq_univ x).symm ▸ mem_univ _, d.projective _⟩
  have hVa : P.IsAdmissible :=
    hadm hc ((congrArg Prod.fst h₀.figure_eq).ge
      (Or.inr (mem_image_of_mem _ ((columnFigure_coupon_fst (G, true) (A, true) _).2
        ⟨false, 0, legBase false, ⟨by norm_num [legBase], by norm_num [legBase]⟩, 1, one_pos, 1,
          one_pos, 0, rfl⟩))))
  have hWa : P'.IsAdmissible := by
    let z₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
      ((1 / 2, rowPlace 1, 0), (0, 0, 1 * outward true), (1, 0, 0), A)
    have hz₀ : z₀ ∈ (columnFigure (RibbonDiagramB.id
        (FreeMonoidalCategory.tensor (.of (G, true)) (.of (A, true))))).1 :=
      (mem_columnFigure_id_pair_iff (G, true) (A, true)).2
        ⟨1, 0, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    rcases (congrArg Prod.fst h₀.graph_core).ge (Or.inr (mem_image_of_mem _ hz₀)) with hz | hz
    · exact hadm hc'
        ((congrArg Prod.fst h₀.graph_map).le (mem_image_of_mem _ hz))
    · exact absurd (fst_mem_of_mem_coreFigure _ _ hz)
        (by simpa [z₀, rowPlace] using (hleft₀ 0 h0).2)
  obtain ⟨Z₁, _, e, θ₀, hθ₀, l, B, he, hei, heθ, hB, hvals, hval⟩ :=
    hlaw P P' τ₀ σ₀ ψ₀ χ₀ U₀ graph₀ rest₀ h₀ hleft₀ hVa hWa hc hc'
  rw [← closedValue_eq_of_isInvariantExtension hθ hD Z d hZ₀ P hVa hc,
    ← closedValue_eq_of_isInvariantExtension hθ hD Z d hZ₀ P' hWa hc'] at hval
  have hwt := hs hgV hgW hg (fun x => j (e x)) (hP.isLocalDiffeomorph.contMDiff.continuous.comp he)
    (hP.injective.comp hei) θ₀ hθ₀ (fun i q => (congrArg j (heθ i q)).trans (hjτ i q)) B hB hvals
  have hvec : ∀ {M : DecoratedCobordism DecoratedSurface.empty S} {X}, M.IsGluing N X →
      Z.unit.inv.hom ((Z.map N).hom (SkeinStructure.GraphBasis.fillingVector Z.map Z.unit M)) =
        DefectTQFT.closedValue Z.map Z.unit X := fun h =>
    congrArg Z.unit.inv.hom (Z.vector_of_isGluing h).symm
  rw [map_sub, map_smul, map_sub, map_smul, hvec hgW, hvec hgV, sub_eq_zero, smul_eq_mul]
  rw [Z.closedValue_of_isGluing (DecoratedCobordism.isGluing_of_isPart hP hQ hcompl (by omega)),
    Z.closedValue_of_isGluing (DecoratedCobordism.isGluing_of_isPart hP' hQ' hcompl' (by omega)),
    hval, hwP, hwP', hwt]
  ring_nf

include hθ hD in
/-- **One manifold spans.**  In a theory of a modular category the vectors of the graphs in one
connected manifold span the space of its boundary, when this is connected. -/
theorem span_manifoldVectors_eq_top (S : DecoratedSurface C) [ConnectedSpace S.surface.carrier]
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [ConnectedSpace B.carrier] :
    Submodule.span k (manifoldVectors Z.map Z.unit B) = ⊤ := by
  obtain ⟨G, hG⟩ := exists_hasTradeLaw hθ hD Z (𝟙_ C)
  exact SkeinStructure.GraphBasis.span_manifoldVectors_eq_top (isLocalTheory hθ hD Z) hG
    one_ne_zero ((eval_loopExpr_unit hθ).trans (one_smul k _).symm) B

end ShortProofs.SurgeryHQFT

end
