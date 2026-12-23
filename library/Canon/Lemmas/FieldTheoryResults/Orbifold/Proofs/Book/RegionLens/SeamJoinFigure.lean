/-
The figure of a closed book joined from its leaves and their complement.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeGlued
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.LeafCollar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.Member
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensFilling
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LeafBand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.FilledClosing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.LeafExpansion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.HalfSurface

/-!
# The figure of the seam join

The seam of the filling of a list is the union of the seams of the leaves, and so are the straight
ribbons over the marks dual to its triangulation.  When the leaves are glued to bands and both
are read in the lenses, a graph in the closed book joined along the seam from the graphs at the
leaves and a graph on their complement has the figure of the latter off the bands and the readings
of the glued graphs at the leaves.

## Main results

* `FieldTheoryResults.Orbifold.IsStateSum.ribbonsOver_listTriangulation`: the ribbons over the marks.
* `FieldTheoryResults.Orbifold.IsLensFamily.figure_seamJoin`: the figure.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.MappingCylinder DefectTQFT.SurgeryHQFT.OpenBook
open SkeinStructure.GraphBasis (Model.bordism Model.toSpace Model.solid)

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Marks

variable {C : Type u} {F F' : BordismB.ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- A ribbon over the image of a mark is the ribbon over the mark along the composed lines. -/
theorem coreFigure_surfaceImage {Ψ : ℝ × F'.carrier → X} {h : F.carrier → F'.carrier}
    {p : MarkedPoint C F} {p' : MarkedPoint C F'} {s : ℝ} (hpt : p'.pt = h p.pt)
    (hpos : p'.positive = p.positive) (hcol : p'.colour = p.colour)
    (hh : MDifferentiableAt (𝓡 2) (𝓡 2) h p.pt)
    (hΨ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (s, h p.pt))
    (hvec : (p'.vec : EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡 2) (𝓡 2) h p.pt p.vec) :
    coreFigure Ψ p' s = coreFigure (Ψ ∘ Prod.map id h) p s := by
  obtain ⟨pt', pos', v', hv', col'⟩ := p'
  obtain rfl : pt' = h p.pt := hpt
  obtain rfl : pos' = p.positive := hpos
  obtain rfl : col' = p.colour := hcol
  have hsurf : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (s, y)) (h p.pt) :=
    hΨ.comp (h p.pt) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have e : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (s, y)) (h p.pt) v' :
      EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => (Ψ ∘ Prod.map id h) (s, y)) p.pt p.vec := by
    refine Eq.trans ?_ (mfderiv_comp_apply p.pt hsurf hh p.vec).symm
    exact congrArg _ hvec
  refine Set.ext fun z => exists_congr fun α => and_congr_right fun _ => exists_congr fun β =>
    and_congr_right fun _ => exists_congr fun c => iff_of_eq (congrArg (z = ·) ?_)
  exact figurePoint_ext rfl rfl (congrArg (fun u : EuclideanSpace ℝ (Fin (2 + 1)) => β • u + _) e) _

/-- Straight ribbons depend on the rays of the framings only. -/
theorem ribbonsOver_subset_of_raysInto {Ψ : ℝ × F.carrier → X} {P Q : Set (MarkedPoint C F)}
    (h : RaysInto P Q) (I : Set ℝ) : ribbonsOver Ψ P I ⊆ ribbonsOver Ψ Q I := by
  intro z hz
  obtain ⟨p, hp, v, hv, hz⟩ := mem_ribbonsOver_iff.1 hz
  obtain ⟨⟨pt', pos', v', hv', col'⟩, hq, hpt, hpos, hcol, c, hc, hvec⟩ := h p hp
  obtain rfl : pt' = p.pt := hpt
  obtain rfl : pos' = p.positive := hpos
  obtain rfl : col' = p.colour := hcol
  obtain ⟨α, hα, β, hβ, γ, rfl⟩ := hz
  refine mem_ribbonsOver_iff.2 ⟨_, hq, v, hv, α, hα, β / c, div_pos hβ hc, γ,
    figurePoint_ext rfl rfl ?_ _⟩
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (v, y)) p.pt
  have e : ∀ x x' : EuclideanSpace ℝ (Fin 2), x' = c • x → β • L x = (β / c) • L x' := by
    rintro x _ rfl
    rw [map_smul, smul_smul, div_mul_cancel₀ _ hc.ne']
  exact congrArg (fun u : EuclideanSpace ℝ (Fin (2 + 1)) => u + _) (e p.vec v' hvec)

/-- The ribbons over the marks of a disjoint union are those over the marks of the summands. -/
theorem ribbonsOver_sum (P : Set (MarkedPoint C F)) (Q : Set (MarkedPoint C F'))
    {Ψ : ℝ × (F.sum F').carrier → X}
    (hΨ : ∀ y, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (0, y)) :
    ribbonsOver Ψ (MarkedPoint.inl '' P ∪ MarkedPoint.inr '' Q) {0} =
        ribbonsOver (Ψ ∘ Prod.map id Sum.inl) P {0} ∪
          ribbonsOver (Ψ ∘ Prod.map id Sum.inr) Q {0} ∧
      (∀ y, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (Ψ ∘ Prod.map id Sum.inl)
        (0, y)) ∧
      ∀ y, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (Ψ ∘ Prod.map id Sum.inr)
        (0, y) := by
  let il : F.carrier → (F.sum F').carrier := Sum.inl
  let ir : F'.carrier → (F.sum F').carrier := Sum.inr
  have hl : ∀ y, MDifferentiableAt (𝓡 2) (𝓡 2) il y := fun y =>
    (isLocalDiffeomorphAt_inl (n := ∞) y).mdifferentiableAt (by simp)
  have hr : ∀ y, MDifferentiableAt (𝓡 2) (𝓡 2) ir y := fun y =>
    (isLocalDiffeomorphAt_inr (n := ∞) y).mdifferentiableAt (by simp)
  refine ⟨(biUnion_union _ _ _).trans (congrArg₂ (· ∪ ·) ?_ ?_),
    fun y => MDifferentiableAt.comp (f := Prod.map id il) (0, y) (hΨ (il y))
      (mdifferentiableAt_id.prodMap (hl y)),
    fun y => MDifferentiableAt.comp (f := Prod.map id ir) (0, y) (hΨ (ir y))
      (mdifferentiableAt_id.prodMap (hr y))⟩
  · refine biUnion_image.trans (iUnion₂_congr fun p _ => iUnion₂_congr fun v hv => ?_)
    obtain rfl : v = 0 := hv
    exact coreFigure_surfaceImage rfl rfl rfl (hl _) (hΨ _)
      (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
        (mfderiv_sumInl (p := (Sum.inl p.pt : F.carrier ⊕ F'.carrier)))).symm
  · refine biUnion_image.trans (iUnion₂_congr fun p _ => iUnion₂_congr fun v hv => ?_)
    obtain rfl : v = 0 := hv
    exact coreFigure_surfaceImage rfl rfl rfl (hr _) (hΨ _)
      (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
        mfderiv_sumInr).symm

/-- **A map that follows two bicollars over a map of the seams** carries the ribbons on the one
seam to ribbons along the other. -/
theorem map_seamRibbons_comp [Category.{v} C] {A B A' B' : BordismB.ClosedOrientedManifold 2}
    {W : BordismB A F} {U : BordismB F B} {Z : BordismB A B} {W' : BordismB A' F'}
    {U' : BordismB F' B'} {Z' : BordismB A' B'} {j₁ : W.carrier → Z.carrier}
    {j₂ : U.carrier → Z.carrier} {k₁ : W'.carrier → Z'.carrier} {k₂ : U'.carrier → Z'.carrier}
    (hg : BordismB.IsGluing W U Z j₁ j₂) (hg' : BordismB.IsGluing W' U' Z' k₁ k₂)
    {e : F.carrier → F'.carrier} (he : MDifferentiable (𝓡 2) (𝓡 2) e)
    {ψ : Z.carrier → Z'.carrier} {P : Set (MarkedPoint C F)}
    (hψd : ∀ y, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ
      (j₂ (U.inCollar (Manifold.halfLineMk 0, y))))
    (h₁ : ∀ p, ψ (j₁ (W.outCollar p)) = k₁ (W'.outCollar (p.1, e p.2)))
    (h₂ : ∀ᶠ u in 𝓝[≥] (0 : ℝ), ∀ y, ψ (j₂ (U.inCollar (Manifold.halfLineMk u, y))) =
      k₂ (U'.inCollar (Manifold.halfLineMk u, e y))) :
    BordismFigure.map ψ
        ((ribbonsOver (BordismB.bicollar W U j₁ j₂) P {0}, ∅) : BordismFigure C Z.carrier) =
      (ribbonsOver (BordismB.bicollar W' U' k₁ k₂ ∘ Prod.map id e) P {0}, ∅) := by
  refine Prod.ext ?_ (image_empty _)
  refine (image_iUnion₂ _ _).trans (iUnion₂_congr fun p _ => ?_)
  rw [image_iUnion₂]
  simp only [mem_singleton_iff, iUnion_iUnion_eq_left]
  refine image_coreFigure (f := id) (v := (0 : ℝ)) ?_
    ((hg.isLocalDiffeomorphAt_bicollar p.pt).mdifferentiableAt (by simp))
    (((hg'.isLocalDiffeomorphAt_bicollar _).mdifferentiableAt (by simp)).comp (0, p.pt)
      (mdifferentiableAt_id.prodMap (he p.pt)))
    (hasDerivAt_id _) one_pos ?_
  · rw [hg.bicollar_of_nonneg le_rfl]
    exact hψd p.pt
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h₂
  filter_upwards [(continuous_fst.tendsto ((0 : ℝ), p.pt)).eventually (Iio_mem_nhds hε)]
    with q hq
  obtain ⟨u, y⟩ := q
  show ψ _ = BordismB.bicollar W' U' k₁ k₂ (u, e y)
  rcases le_or_gt u 0 with h0 | h0
  · rw [BordismB.IsGluing.bicollar_of_nonpos h0, h₁, BordismB.IsGluing.bicollar_of_nonpos h0]
  · rw [hg.bicollar_of_nonneg h0.le, hsub ⟨h0.le, hq⟩ y, hg'.bicollar_of_nonneg h0.le]

end Marks

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r} {Val : StateValues D Z}

section List

variable (hV : IsStateSum D Z Val) {I : Type w} {A : I → BordismB.ExtendedSurface}
  (σ : ∀ a, OrderedTriangulation (A a).surface) {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- The straight ribbons over the dual marks of a list are those at its leaves. -/
theorem ribbonsOver_dualSurface_list : ∀ (l : FreeMagma (Option I))
    {Ψ : ℝ × (listSurface A l).surface.carrier → X},
    (∀ y, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (0, y)) →
    ribbonsOver Ψ (D.dualSurface (listSurface A l) (hV.listTriangulation A σ l)).marks {0} =
      ⋃ i : ListLeaf l, ribbonsOver (Ψ ∘ Prod.map id (ListLeaf.surfaceMap A l i))
        (D.dualSurface (A i.label) (σ i.label)).marks {0}
  | .of none, Ψ, _ => by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun i => i.elim)
    obtain ⟨p, -⟩ := mem_ribbonsOver_iff.1 hz
    exact isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.pt
  | .of (some a), Ψ, _ => (iUnion_const (ι := Unit) _).symm
  | .mul l l', Ψ, hΨ => by
    have hm := marks_markedList_mul
      (m := fun l => (D.dualSurface (listSurface A l) (hV.listTriangulation A σ l)).marks)
      (hf := fun l => (D.dualSurface _ (hV.listTriangulation A σ l)).finite_marks)
      (hi := fun l => (D.dualSurface _ (hV.listTriangulation A σ l)).injOn_pt)
      (fun l l' => hV.dualSurface_unionTriangulation _ _ _ _) l l'
    refine (congrArg (fun P => ribbonsOver Ψ P {0}) hm.symm).trans ?_
    obtain ⟨e, hl, hr⟩ := ribbonsOver_sum (F := (listSurface A l).surface)
      (F' := (listSurface A l').surface)
      (D.dualSurface (listSurface A l) (hV.listTriangulation A σ l)).marks
      (D.dualSurface (listSurface A l') (hV.listTriangulation A σ l')).marks hΨ
    refine e.trans ((congrArg₂ (· ∪ ·) (ribbonsOver_dualSurface_list l hl)
      (ribbonsOver_dualSurface_list l' hr)).trans
      (iUnion_sum (s := fun i : ListLeaf l ⊕ ListLeaf l' =>
        ribbonsOver (Ψ ∘ Prod.map id (ListLeaf.surfaceMap A (.mul l l') i))
          (D.dualSurface (A (ListLeaf.label (l := .mul l l') i))
            (σ (ListLeaf.label (l := .mul l l') i))).marks {0})).symm)

/-- **The straight ribbons over the marks of a list**: those at its leaves. -/
theorem IsStateSum.ribbonsOver_listTriangulation {l : FreeMagma (Option I)}
    {Ψ : ℝ × (listSurface A l).surface.carrier → X}
    (hΨ : ∀ y, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (0, y)) :
    ribbonsOver Ψ (halfDualSurface D (listSurface A l) (hV.listTriangulation A σ l)).marks {0} =
      ⋃ i : ListLeaf l, ribbonsOver (Ψ ∘ Prod.map id (ListLeaf.surfaceMap A l i))
        (halfDualSurface D (A i.label) (σ i.label)).marks {0} := by
  have key : ∀ {S : BordismB.ExtendedSurface} (τ : OrderedTriangulation S.surface)
      (Φ : ℝ × S.surface.carrier → X), ribbonsOver Φ (halfDualSurface D S τ).marks {0} =
        ribbonsOver Φ (D.dualSurface S τ).marks {0} := fun τ Φ =>
    Subset.antisymm (ribbonsOver_subset_of_raysInto (sameRays_halfDualSurface D _ τ).1 _)
      (ribbonsOver_subset_of_raysInto (sameRays_halfDualSurface D _ τ).2 _)
  rw [key, ribbonsOver_dualSurface_list hV σ l hΨ]
  exact iUnion_congr fun i => (key _ _).symm

end List

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The points of a graph inside a bordism are off both ends. -/
theorem notMem_ends_of_mem_figure {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) {x : W.carrier}
    (hx : x ∈ Sigma.fst '' T.figure.1 ∪ ⋃ w ∈ T.figure.2, range w.1) :
    x ∉ W.inCollar '' {p | p.1.1 0 = 0} ∧ x ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
  rw [← T.iUnion_chart_image_support_eq] at hx
  obtain ⟨h, q, hq, rfl⟩ := mem_iUnion.1 hx
  constructor <;> rintro ⟨⟨u, y⟩, hu, he⟩ <;>
    obtain rfl : u = Manifold.halfLineMk 0 := Manifold.halfLine_ext
      (hu.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
  exacts [T.chart_ne_inEnd h (T.support_subset_nhd hq) y he.symm,
    T.chart_ne_outEnd h (T.support_subset_nhd hq) y he.symm]

namespace IsLensFamily

variable {I : Type w} {π : I → ℕ} {l : FreeMagma (Option I)} {n : ℕ} {Y : Type v'}
  [TopologicalSpace Y] {y₀ : Y} {H : Type w'} [Group H] {φ : FundamentalGroup.Concat Y y₀ ≃* H}
  {V : BordismB BordismB.ExtendedSurface.empty.surface BordismB.ExtendedSurface.empty.surface}
  {γ : C(V.carrier, Y)} {word : List (Fin (n - 1) × Bool)} {t : Fin n → H}
  {d : ReshetikhinTuraev.Component word → H} {P : Presentation φ word t d V.orientation γ}
  {a : ListLeaf l → ℕ} {hL : IsRegionLayout word (fun i : ListLeaf l => π i.label) a}
  {δ : ∀ i : ListLeaf l, RegionIndex (π i.label) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ListLeaf l → ℝ × ℝ × ℝ → ℂ} {b κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ i : ListLeaf l, C(closedRounded (π i.label), V.carrier)}
  (hΦ : IsLensFamily (ι := ListLeaf l) (g := fun i : ListLeaf l => π i.label) P hL δ K b κ ρ Φ)

include hΦ in
/-- **The figure of the seam join**: off the bands the figure of the complement, and in the lens
of each leaf the reading of the gluing of its graph to that of its band. -/
theorem figure_seamJoin (hV : IsStateSum D Z Val)
    {σ : ∀ g, OrderedTriangulation (atomSurface g).surface}
    {τ₀ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface}
    {W' : BordismB (listSurface (fun a => atomSurface (π a)) l).surface
      BordismB.ExtendedSurface.empty.surface} {j : C(W'.carrier, V.carrier)}
    (hW : IsLensComplement Φ W' (ListLeaf.surfaceMap (fun a => atomSurface (π a)) l) j)
    {j₁ : (listFilling (fun a => memberFilling (π a)) l).toBordismB.carrier → V.carrier}
    (hj : BordismB.IsGluing (listFilling (fun a => memberFilling (π a)) l).toBordismB W' V j₁ j)
    (hplace : ∀ (i : ListLeaf l) (x : (Model.bordism (π i.label)).carrier)
      (hx : Model.toSpace (π i.label) x ∈ closedRounded (π i.label)),
      j₁ (ListLeaf.map (fun a => memberFilling (π a)) l i x) = Φ i ⟨_, hx⟩)
    {m : ℝ} {lev : ListLeaf l → ℝ → ℝ} (hlev : ∀ i : ListLeaf l, IsBandLevel (π i.label) m (lev i))
    {mT : ∀ i : ListLeaf l, Set (MarkedPoint C (atomSurface (π i.label)).surface)}
    {fT : ∀ i, (mT i).Finite} {iT : ∀ i, (mT i).InjOn MarkedPoint.pt}
    (G : ∀ i : ListLeaf l, CobordismGraph (S := DecoratedSurface.empty)
      (S' := halfDualSurface D (atomSurface (π i.label)) (σ (π i.label)))
      (Model.bordism (π i.label)))
    (G' : ∀ i : ListLeaf l, CobordismGraph
      (S := halfDualSurface D (atomSurface (π i.label)) (σ (π i.label)))
      (S' := ⟨atomSurface (π i.label), mT i, fT i, iT i⟩)
      (BordismB.cylinder (atomSurface (π i.label)).surface))
    {Xl : ∀ i : ListLeaf l, DecoratedCobordism DecoratedSurface.empty
      (⟨atomSurface (π i.label), mT i, fT i, iT i⟩ : DecoratedSurface C)}
    {jl₁ : ∀ i : ListLeaf l, (Model.bordism (π i.label)).carrier → (Xl i).toBordismB.carrier}
    {jl₂ : ∀ i : ListLeaf l, (BordismB.cylinder (atomSurface (π i.label)).surface).carrier →
      (Xl i).toBordismB.carrier}
    {jX : ∀ i : ListLeaf l, (Xl i).toBordismB.carrier → ℝ × ℝ × ℝ}
    (hgl : ∀ i : ListLeaf l, BordismB.IsGluing (Model.bordism (π i.label))
      (BordismB.cylinder (atomSurface (π i.label)).surface) (Xl i).toBordismB (jl₁ i) (jl₂ i))
    (hsl : ∀ i, (Xl i).graph.support = jl₁ i '' (G i).support ∪ jl₂ i '' (G' i).support)
    (hfl₁ : ∀ i, {z ∈ (Xl i).graph.figure.1 | z.1 ∉
        range (jl₁ i ∘ (Model.bordism (π i.label)).outEnd)} =
      ((G i).figure.map (jl₁ i)).1 ∪ ((G' i).figure.map (jl₂ i)).1)
    (hfl₂ : ∀ i, (Xl i).graph.figure.2 =
      ((G i).figure.map (jl₁ i)).2 ∪ ((G' i).figure.map (jl₂ i)).2)
    (hjl₁ : ∀ i x, jX i (jl₁ i x) = Model.toSpace (π i.label) x)
    (hjl₂ : ∀ i x, jX i (jl₂ i x) = (bandMap (hlev i) x).1)
    (hjd : ∀ i, ∀ x ∈ (𝓡∂ (2 + 1)).interior (Xl i).toBordismB.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (jX i) x ∧
        jX i x ∈ openRounded (π i.label))
    (G₀ : CobordismGraph
      (S := halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
        (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
      (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ₀) W')
    (F₁ : CobordismGraph (S := DecoratedSurface.empty)
      (S' := halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
        (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
      (listFilling (fun a => memberFilling (π a)) l).toBordismB)
    (T₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) V)
    (hF : F₁.figure = leafFigure (fun a => memberFilling (π a)) l fun i => (G i).figure)
    (hsup : T₀.support = j₁ '' F₁.support ∪ j '' G₀.support)
    (h₁ : {z ∈ T₀.figure.1 | z.1 ∉
        range (j₁ ∘ (listFilling (fun a => memberFilling (π a)) l).toBordismB.outEnd)} =
      (F₁.figure.map j₁).1 ∪ (G₀.figure.map j).1)
    (h₂ : T₀.figure.2 = (F₁.figure.map j₁).2 ∪ (G₀.figure.map j).2)
    {R : BordismFigure C V.carrier}
    (hR : G₀.figure.map j =
      R ⊔ ⨆ i, (G' i).figure.map fun z => Φ i (bandMap (hlev i) z)) :
    T₀.figure = R ⊔ ⨆ i, (Xl i).graph.figure.map (lensRead P κ (K i) ∘ jX i) := by
  set Ψ := BordismB.bicollar (listFilling (fun a => memberFilling (π a)) l).toBordismB W' j₁ j
  let L := fun i => lensRead P κ (K i) ∘ jX i
  have hread : ∀ (i : ListLeaf l) p (hp : p ∈ openRounded (π i.label)),
      Φ i ⟨p, le_of_lt (α := ℝ) hp⟩ = lensRead P κ (K i) p := fun i p hp =>
    hΦ.apply_inside i _ hp
  have hLd : ∀ i : ListLeaf l, ∀ x ∈ (𝓡∂ (2 + 1)).interior (Xl i).toBordismB.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (L i) x := fun i x hx =>
    (((hΦ.lensRead_properties i).1 _ (hjd i x hx).2).1.mdifferentiableAt (by simp)).comp x
      (hjd i x hx).1
  have hone : ∀ (i : ListLeaf l) x, L i (jl₁ i x) =
      j₁ (ListLeaf.map (fun a => memberFilling (π a)) l i x) :=
    fun i x => by
    have hs : Model.toSpace (π i.label) x ∈ openRounded (π i.label) :=
      solid_subset_openRounded (SkeinStructure.GraphBasis.Model.range_toSpace (π i.label) ▸
        mem_range_self x)
    show lensRead P κ (K i) (jX i (jl₁ i x)) = _
    rw [hjl₁]
    exact (hread i _ hs).symm.trans (hplace i x _).symm
  have hband : ∀ i : ListLeaf l, ∀ z ∉ (BordismB.cylinder
      (atomSurface (π i.label)).surface).outCollar '' {p | p.1.1 0 = 0},
      (bandMap (hlev i) z).1 ∈ openRounded (π i.label) := fun i z hz =>
    ((image_bandMap_compl_top (hlev i)).subset ⟨z, hz, rfl⟩).1
  have htwo : ∀ i : ListLeaf l, ∀ z, (bandMap (hlev i) z).1 ∈ openRounded (π i.label) →
      L i (jl₂ i z) = Φ i (bandMap (hlev i) z) := fun i z hp => by
    show lensRead P κ (K i) (jX i (jl₂ i z)) = _
    rw [hjl₂, ← hread i _ hp]
  -- the points of the two pieces are inside
  have hint₁ : ∀ i : ListLeaf l, ∀ x ∉ (Model.bordism (π i.label)).outCollar '' {p | p.1.1 0 = 0},
      jl₁ i x ∈ (𝓡∂ (2 + 1)).interior (Xl i).toBordismB.carrier := fun i x hx => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, (hgl i).left_mem_boundary_iff,
      (Model.bordism (π i.label)).boundary_eq]
    rintro ⟨⟨⟨u, y⟩, -⟩ | h, -⟩
    exacts [isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) y, hx h]
  have hint₂ : ∀ i : ListLeaf l, ∀ z ∉ (BordismB.cylinder
      (atomSurface (π i.label)).surface).outCollar '' {p | p.1.1 0 = 0},
      jl₂ i z ∈ (𝓡∂ (2 + 1)).interior (Xl i).toBordismB.carrier :=
    fun i z hz => by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, (hgl i).right_mem_boundary_iff,
        (BordismB.cylinder _).boundary_eq]
      rintro ⟨h | h, hn⟩
      exacts [hn h, hz h]
  -- a leaf
  have hleft : ∀ i : ListLeaf l, ((G i).figure.map (jl₁ i)).map (L i) =
      (G i).figure.map fun x => j₁ (ListLeaf.map (fun a => memberFilling (π a)) l i x) :=
    fun i => by
    rw [BordismFigure.map_map_of_mem _ _ _ (fun z hz => ((hgl i).isLocalDiffeomorphAt_left _
        ((G i).fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp))
      (fun z hz => hLd i _ (hint₁ i _ ((G i).fst_mem_of_mem_figure hz).2.2))]
    exact congrArg (BordismFigure.map · _) (funext (hone i))
  -- a band
  have hright : ∀ i : ListLeaf l, ((G' i).figure.map (jl₂ i)).map (L i) =
      (G' i).figure.map fun z => Φ i (bandMap (hlev i) z) := fun i => by
    rw [BordismFigure.map_map_of_mem _ _ _ (fun z hz => ((hgl i).isLocalDiffeomorphAt_right _
        ((G' i).fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp))
      (fun z hz => hLd i _ (hint₂ i _ ((G' i).fst_mem_of_mem_figure hz).2.2))]
    refine BordismFigure.map_congr (fun z hz => ?_) fun w hw q => htwo i _ (hband i _
      (notMem_ends_of_mem_figure (G' i) (Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩))).2)
    filter_upwards [(continuous_subtype_val.comp (bandMap (hlev i)).continuous).continuousAt
      |>.preimage_mem_nhds ((isOpen_openRounded _).mem_nhds
        (hband i _ ((G' i).fst_mem_of_mem_figure hz).2.2))] with y hy using htwo i y hy
  -- a seam
  have hΨ : ∀ y, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (0, y) := fun y =>
    (hj.isLocalDiffeomorphAt_bicollar y).mdifferentiableAt (by simp)
  have hseam : ∀ i : ListLeaf l, BordismFigure.map (L i)
      ((ribbonsOver (BordismB.bicollar (Model.bordism (π i.label))
          (BordismB.cylinder (atomSurface (π i.label)).surface) (jl₁ i) (jl₂ i))
          (halfDualSurface D (atomSurface (π i.label)) (σ (π i.label))).marks {0}, ∅) :
        BordismFigure C (Xl i).toBordismB.carrier) =
      (ribbonsOver (Ψ ∘ Prod.map id (ListLeaf.surfaceMap (fun a => atomSurface (π a)) l i))
        (halfDualSurface D (atomSurface (π i.label)) (σ (π i.label))).marks {0}, ∅) := by
    intro i
    refine map_seamRibbons_comp (hgl i) hj
      ((ListLeaf.isLocalDiffeomorph_surfaceMap (A := fun a => atomSurface (π a)) l i
        ).mdifferentiable (by simp))
      (fun y => hLd i _ (hint₂ i _ fun ⟨_, _, he⟩ =>
        (BordismB.cylinder _).inCollar_ne_outCollar _ _ he.symm))
      (fun p => (hone i _).trans (congrArg j₁
        (ListLeaf.map_outCollar (fun a => memberFilling (π a)) l i p))) ?_
    -- both sides run along the collar in space
    filter_upwards [eventually_bandMap_inCollar (hlev i), hW.collar i] with u hu hu' y
    refine (htwo i _ (hband i _ fun ⟨_, _, he⟩ =>
      (BordismB.cylinder _).inCollar_ne_outCollar _ _ he.symm)).trans ?_
    exact (congrArg (Φ i) (hu y)).trans (hu' y).symm
  -- the glued graphs at the leaves
  have hX : ∀ i : ListLeaf l, (Xl i).graph.figure.map (L i) =
      ((G i).figure.map fun x => j₁ (ListLeaf.map (fun a => memberFilling (π a)) l i x)) ⊔
        (((G' i).figure.map fun z => Φ i (bandMap (hlev i) z)) ⊔
          (ribbonsOver (Ψ ∘ Prod.map id (ListLeaf.surfaceMap (fun a => atomSurface (π a)) l i))
            (halfDualSurface D (atomSurface (π i.label)) (σ (π i.label))).marks {0}, ∅)) :=
    fun i => by
      rw [DecoratedCobordism.figure_eq_of_isGluing
        (M := (⟨Model.bordism (π i.label), G i, 0⟩ : DecoratedCobordism DecoratedSurface.empty
          (halfDualSurface D (atomSurface (π i.label)) (σ (π i.label)))))
        (N := (⟨_, G' i, 0⟩ : DecoratedCobordism
          (halfDualSurface D (atomSurface (π i.label)) (σ (π i.label)))
          ⟨atomSurface (π i.label), mT i, fT i, iT i⟩))
        (hgl i) (hsl i) (hfl₁ i) (hfl₂ i), BordismFigure.map_sup, BordismFigure.map_sup,
        hleft, hright]
      exact congrArg (fun x => _ ⊔ (_ ⊔ x)) (hseam i)
  -- the leaves together
  have hF₁ : F₁.figure.map j₁ =
      ⨆ i, (G i).figure.map fun x => j₁ (ListLeaf.map (fun a => memberFilling (π a)) l i x) := by
    have hd : ∀ i : ListLeaf l, ∀ z ∈ (G i).figure.1,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁
          (ListLeaf.map (fun a => memberFilling (π a)) l i z.1) :=
      fun i z hz => (hj.isLocalDiffeomorphAt_left _ (by
        rintro ⟨⟨u, y⟩, hu, he⟩
        obtain ⟨c, y, rfl⟩ := ListLeaf.exists_surfaceMap_eq l y
        rw [← ListLeaf.map_outCollar (fun a => memberFilling (π a)) l c (u, y)] at he
        obtain rfl : c = i := (ListLeaf.existsUnique_mem_range (fun a => memberFilling (π a)) l
          _).unique ⟨_, he⟩ ⟨_, rfl⟩
        exact ((G c).fst_mem_of_mem_figure hz).2.2
          ⟨(u, y), hu, ListLeaf.injective_map (fun a => memberFilling (π a)) l c he⟩
          )).mdifferentiableAt
          (by simp)
    rw [hF]
    refine Eq.trans ?_ (iSup_congr fun i => BordismFigure.map_map_of_mem _ _ (G i).figure
      (fun z _ => ListLeaf.mdifferentiable_map (fun a => memberFilling (π a)) l i z.1) (hd i))
    refine Prod.ext ?_ ?_ <;>
      simp only [leafFigure, BordismFigure.map, Prod.fst_iSup, Prod.snd_iSup, iSup_eq_iUnion,
        image_iUnion]
  have hmarks : ((ribbonsOver Ψ (halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
        (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l)).marks {0}, ∅) :
      BordismFigure C V.carrier) = ⨆ i : ListLeaf l,
        (ribbonsOver (Ψ ∘ Prod.map id (ListLeaf.surfaceMap (fun a => atomSurface (π a)) l i))
          (halfDualSurface D (atomSurface (π i.label)) (σ (π i.label))).marks {0}, ∅) := by
    rw [hV.ribbonsOver_listTriangulation _ hΨ]
    exact Prod.ext (by simp only [Prod.fst_iSup, iSup_eq_iUnion]) (by simp [Prod.snd_iSup])
  have h := DecoratedCobordism.figure_eq_of_isGluing
    (M := (⟨_, F₁, 0⟩ : DecoratedCobordism DecoratedSurface.empty
      (halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
        (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))))
    (N := (⟨W', copyMarks (fn := (halfDualSurface D _ _).finite_marks)
        (jn := (halfDualSurface D _ _).injOn_pt) (fn' := finite_empty) (jn' := injOn_empty _) G₀ rfl
        (marks_eq_empty_of_empty _), 0⟩ : DecoratedCobordism
      (halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
        (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
      DecoratedSurface.empty))
    (X := (⟨V, T₀, 0⟩ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty))
    hj (hsup.trans (congrArg (fun S => _ ∪ j '' S) (support_copyMarks_empty
      (A := fun a => atomSurface (π a)) (W := ⟨W', 0⟩) G₀).symm)) h₁ h₂
  refine h.trans ((congrArg₂ (· ⊔ ·) hF₁ (congrArg₂ (· ⊔ ·) hR hmarks)).trans ?_)
  rw [iSup_congr hX, iSup_sup_eq, iSup_sup_eq]
  ac_rfl

end IsLensFamily

end FieldTheoryResults.Orbifold

end
