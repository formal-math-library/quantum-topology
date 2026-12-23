/-
The number of a book with references in its regions.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LensFigure
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LensSystems
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.RegionNumber
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LeafChoice
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RegionsBook

/-!
# The number of a book with references in its regions

A closed graph is joined from graphs in members at the leaves and the dual graph of the book
pushed off the lenses.  When every leaf has a reference, the figure of this graph is that of the
book off the lenses with the readings of the references in them, so its number is the surgery sum
of the book followed by an operator of the row which, after the reordering to the sweep, is the
product of the values of the references on the blocks of their regions.

## Main results

* `FurtherProofs.Orbifold.exists_bookSide`: the number.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT DefectTQFT.TetraSystem TensorCat
open Set Function Autonomous Filter Topology
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookLayering bookFlips rowTable slots)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint
  straightDomain centroid)
open DefectTQFT.BookPicture (signedIso)
open ReshetikhinTuraev (Component anomalyFactor surgeryFactor)
open TangleB.RibbonCat (signedObj)
open SkeinStructure.GraphBasis (Model.toSpace)
open FieldTheoryResults.Orbifold
open RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherProofs.Orbifold

/-- A cut off that keeps the order of the time moves it by less than half of its span. -/
theorem height_lt_of_isLensProfile {Y : Type} [TopologicalSpace Y] {ρ : Y → ℝ} {χ : ℝ → ℝ}
    {h c : ℝ} (H : IsLensProfile ρ χ h) (hc : 0 < c) (hone : ∀ s, s ≤ c / 2 → χ s = 1)
    (hzero : ∀ s, c ≤ s → χ s = 0) : h < c / 2 := by
  have h' : c / 2 + h * χ (c / 2) < c + h * χ c := H.strictMono (half_lt_self hc)
  rw [hone _ le_rfl, hzero _ le_rfl] at h'
  linarith

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r}
  {V : StateValues D Z} {δ : ∀ g, RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K₀ : ℕ → ℝ × ℝ × ℝ → ℂ} {h₀ : ∀ g, 1 + g ≤ g + 2} {hδ : ∀ g, IsRegionPattern g (δ g)}
  {hK₀ : ∀ g, IsRegionChart (h₀ g) (δ g) (K₀ g)}

open scoped Classical in
/-- **The number of a book with references in its regions.**  For straightenings of the book that
depend only on its lenses and the references, the number of every graph joined from the graphs of
the leaves and the dual graph of the pushed book is the anomaly factor times the surgery sum of
the traces of the book followed by operators of the row that, moved to the sweep, are the values
of the references on the blocks of the regions. -/
theorem exists_bookSide (hC : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    [Fintype (TensorCat.SimpleClass C)] (hV : IsStateSum D Z V)
    (A : ∀ g, RegionCollar (hδ g) (hK₀ g))
    (v : ∀ g, Fin (A g).system.card → Fin 4 → Fin 4 → ℕ)
    {I : Type v} (π : I → ℕ) (l : FreeMagma (Option I))
    (G : ∀ i : ListLeaf l, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface (π i.label)) (A (π i.label)).triangulation)
      (memberFilling (π i.label)).toBordismB)
    {w₀ : ∀ i : ListLeaf l, List (Fin (π i.label + 2 - 1) × Bool)}
    {s₀ : ∀ i, BookShears (w₀ i)} {sk : ListLeaf l → ℝ} {C₀ : ∀ i, BookChoices (s₀ i) (sk i)}
    {E₀ : ∀ i, BookScene (C₀ i)} {t₀ : ListLeaf l → ℝ} {F₀ : ListLeaf l → Figure C}
    {D₀ : ∀ (i : ListLeaf l) (sl : Fin (π i.label) → C),
      Diagram (blockBoundary D.T sl) (blockBoundary D.T sl)}
    (hR : ∀ i : ListLeaf l, IsLeafReference D (A (π i.label)) (v (π i.label)) (G i) (E₀ i) (t₀ i)
      (F₀ i) (D₀ i))
    {X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty}
    [ConnectedSpace X.toBordismB.carrier] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {ν : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* PUnit.{1}}
    (P : Presentation ν w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
      X.toBordismB.orientation (ContinuousMap.const X.toBordismB.carrier PUnit.unit))
    {a : ListLeaf l → ℕ} (ha : ∀ i, 1 ≤ a i ∧ a i + π i.label < n)
    (hsep : ∀ i i', a i < a i' → a i + π i.label < a i')
    {hL : IsRegionLayout w (fun i : ListLeaf l => π i.label) a}
    {K : ListLeaf l → ℝ × ℝ × ℝ → ℂ} {b c h κ : ℝ} {χ : ℝ → ℝ}
    {ρ : C(SurgeryHQFT.OpenBook.page n, ℝ)}
    {Φ : ∀ i : ListLeaf l, C(closedRounded (π i.label), X.toBordismB.carrier)}
    (hc : 0 < c) (hcF : (bookFlips w).length * c + DefectTQFT.MoveBall.rate ≤ 1 / 2)
    (hχ : ContDiff ℝ ∞ χ) (hone : ∀ s, s ≤ c / 2 → χ s = 1) (hzero : ∀ s, c ≤ s → χ s = 0)
    (hΦ : IsLensFamily P hL (fun i => δ (π i.label)) K b κ ρ Φ)
    (H : IsLensProfile ρ χ h) (hκh : κ * Real.sqrt Canon.HandlebodyProfile.edge < h)
    (hK : ∀ i : ListLeaf l, ∃ W, IsRegionMotion (h₀ := h₀ (π i.label)) (hL.le i) (δ (π i.label))
      (K₀ (π i.label)) W ∧ K i = fun p => W 1 (K₀ (π i.label) p, p.2.2))
    (ec : Fin P.m ≃ Component w)
    (hec : ∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) :
  ∃ (sh : BookShears w) (slack : ℝ) (Ch : BookChoices sh slack),
  ∀ (Cs : Fin (bookLayering w).flips → Set (SurgeryHQFT.OpenBook.page n))
  (hts : ℕ → SurgeryHQFT.OpenBook.page n → ℝ)
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts)
  (η : X.toBordismB.carrier ≃ₜ X.toBordismB.carrier)
  (τ' : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ)
  (rad : Fin (bookFlips w).length × Fin 4 → ℝ),
  (heightLayering hh).IsTimed P.isBookMap_bookMap Ch.straighten η τ' rad →
  (∀ x, rad x < Ch.depth x.1) →
  ∀ {W' : BordismB (listSurface (fun i => atomSurface (π i)) l).surface
      BordismB.ExtendedSurface.empty.surface} {j : C(W'.carrier, X.toBordismB.carrier)},
  IsLensComplement Φ W' (ListLeaf.surfaceMap (fun i => atomSurface (π i)) l) j →
  ∀ {j₁ : (listFilling (fun i => memberFilling (π i)) l).toBordismB.carrier →
    X.toBordismB.carrier},
  BordismB.IsGluing (listFilling (fun i => memberFilling (π i)) l).toBordismB W' X.toBordismB
    j₁ j →
  (∀ (i : ListLeaf l) (x : (SkeinStructure.GraphBasis.Model.bordism (π i.label)).carrier)
      (hx : Model.toSpace (π i.label) x ∈ closedRounded (π i.label)),
    j₁ (ListLeaf.map (fun i => memberFilling (π i)) l i x) = Φ i ⟨_, hx⟩) →
  ∀ {ℓ : Fin (bookFlips w).length →
      C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap (continuous_bookMonodromy w)))}
  (_ : IsLensLift (L := heightLayering hh) P.isBookMap_bookMap η ℓ)
  {lev : ListLeaf l → ℝ → ℝ}
  (hlev : ∀ i : ListLeaf l,
    IsBandLevel (π i.label) (DefectTQFT.MoveBall.rate / (bookFlips w).length / κ) (lev i))
  {col : C(range (lensMap H P.bookMap (continuous_bookMonodromy w)), X.toBordismB.carrier)}
  {f : C(range (lensMap H P.bookMap (continuous_bookMonodromy w)), W'.carrier)}
  {β : ∀ i : ListLeaf l, C((BordismB.cylinder (atomSurface (π i.label)).surface).carrier,
    W'.carrier)}
  {att : {x // cutMate (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
      ℓ x = none} ≃
    Σ i : ListLeaf l, Fin (doublePattern (hδ (π i.label)) (hK₀ (π i.label))).card}
  (hJ : IsAttached col (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
    ℓ (fun i : ListLeaf l => doublePattern (hδ (π i.label)) (hK₀ (π i.label)))
    (fun i : ListLeaf l => (A (π i.label)).system) (fun i => (A (π i.label)).top) f β att)
  (hbd : (⋃ i, β i ''
      {z | FieldTheoryResults.Orbifold.cylinderHeight (atomSurface (π i.label)).surface z = 0}) =
    (𝓡∂ (2 + 1)).boundary W'.carrier),
  (∀ x, j (f x) = x) →
  (∀ i z, j (β i z) = Φ i (bandMap (hlev i) z)) →
  (boundarySystem hJ hbd).IsRegular →
  ∀ (τ₀ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface)
  (G₀ : CobordismGraph
    (S := halfDualSurface D (listSurface (fun i => atomSurface (π i)) l)
      (hV.listTriangulation (fun i => atomSurface (π i)) (fun i => (A (π i)).triangulation) l))
    (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ₀) W'),
  G₀.figure = (datumData D (boundarySystem hJ hbd)
    (joinExponents (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
      (fun i : ListLeaf l => (A (π i.label)).system)
      (bookExponent w (bindingExponent w (classEdge w)))
      fun i => v (π i.label))).innerFigure →
  ∀ (F₁ : CobordismGraph (S := DecoratedSurface.empty)
      (S' := halfDualSurface D (listSurface (fun i => atomSurface (π i)) l)
        (hV.listTriangulation (fun i => atomSurface (π i)) (fun i => (A (π i)).triangulation) l))
      (listFilling (fun i => memberFilling (π i)) l).toBordismB)
    (T₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) X.toBordismB),
    F₁.figure = leafFigure (fun i => memberFilling (π i)) l (fun i => (G i).figure) →
    T₀.support = j₁ '' F₁.support ∪ j '' G₀.support →
    {z ∈ T₀.figure.1 | z.1 ∉
        range (j₁ ∘ (listFilling (fun i => memberFilling (π i)) l).toBordismB.outEnd)} =
      (F₁.figure.map j₁).1 ∪ (G₀.figure.map j).1 →
    T₀.figure.2 = (F₁.figure.map j₁).2 ∪ (G₀.figure.map j).2 →
    ∀ {q : ℕ} (e : Fin q ≃ ListLeaf l), StrictMono (a ∘ e) →
    ∃ Vop : ∀ col : Fin P.m → TensorCat.SimpleClass C,
      listObj signedObj (rowWord D.T fun s => (col (ec.symm (Component.mk w s))).out) ⟶
        listObj signedObj (rowWord D.T fun s => (col (ec.symm (Component.mk w s))).out),
      closedValue Z.map Z.unit (⟨X.toBordismB, T₀, X.weight⟩ :
          DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
            DecoratedSurface.empty) =
        anomalyFactor k θ r X.weight * (surgeryFactor k θ r
            (ReshetikhinTuraev.braidClosureValue.signature w) P.m *
          ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
            endScalar k (ribbonTrace θ
              (bookOp θ D.T (fun s => (col (ec.symm (Component.mk w s))).out)
                  (fun s => congrArg (fun c => (col (ec.symm c)).out)
                    (Component.mk_strandPerm w s))
                  (fun m => datumCoupon D (bookFlips w)[m.1].positive
                    (bookExponent w (bindingExponent w (classEdge w)) m)) ≫ Vop col))) ∧
      ∀ col : Fin P.m → TensorCat.SimpleClass C,
        let sl : Fin n → C := fun s => (col (ec.symm (Component.mk w s))).out
        ∀ (pre post : Fin q → List (SweepLetter C))
          (hWd : ∀ t, sweepWord D.T sl = pre t ++ (regionWord D.T
            (fun m : Fin (π (e t).label) => sl ⟨a (e t) + m, by
              have := ha (e t); have := m.isLt; omega⟩) ++ post t)),
          (∀ t, (pre t).length = 5 * a (e t) + 1) →
          Vop col ≫ sweepMap D.T sl = sweepMap D.T sl ≫ blocksOp sweepObj (sweepWord D.T sl) pre
            (fun t => regionWord D.T fun m : Fin (π (e t).label) => sl ⟨a (e t) + m, by
              have := ha (e t); have := m.isLt; omega⟩) post hWd
            fun t => regionValue hC.1.2 D.T _ (D₀ (e t) _) := by
  classical
  have hB := boundary_eq_empty_of_closed X.toBordismB
  choose W hW hKW using hK
  choose Zs hZc hZd hZ using fun i => (hR i).exists_isCompact (hW i)
  obtain ⟨sh, slack, Ch, HN⟩ := exists_regionNumber hC hr D Z P hB
    (bookExponent w (bindingExponent w (classEdge w))) (isCompact_iUnion hZc)
    (iUnion_subset hZd)
  refine ⟨sh, slack, Ch, ?_⟩
  intro Cs hts hh η τ' rad hT hrad W' j hWc j₁ hgl hplace ℓ hℓ lev hlev colm f β att hJ hbd hjf
    hjβ hreg τ₀ G₀ hG₀ F₁ T₀ hF₁ hsup h₁ h₂ q e he
  have he' : η '' (𝓡∂ (2 + 1)).boundary X.toBordismB.carrier =
      (𝓡∂ (2 + 1)).boundary X.toBordismB.carrier := by rw [hB, image_empty]
  obtain ⟨ec', E, t₂, hec', ht₂, HN⟩ := HN Cs hts hh η he' τ' rad hT hrad
  obtain rfl := componentEquiv_unique P hec' hec
  have hμ : 0 < DefectTQFT.MoveBall.rate / (bookFlips w).length / κ :=
    div_pos
      (div_pos (by norm_num [DefectTQFT.MoveBall.rate]) (Nat.cast_pos.2 (Cell.bookFlips_pos w)))
      hΦ.depth_pos
  choose Xl jl₁ jl₂ G₁ G' hG₁ hG' hgll hsl hfl₁ hfl₂ hread using fun i => (hR i).exists_bookSide
  choose jX inv T' hjl₁ hjl₂ hreg' hinv hdiff hfig hpts using
    fun i => hread i (hW i) hμ (hlev i) ht₂.2
  let F : ListLeaf l → Figure C := fun i =>
    (F₀ i).map (regionMove (W i) (t₀ i) (E₀ i).margin t₂ E.margin)
  have hκc : κ * Real.sqrt Canon.HandlebodyProfile.edge < c := by
    linarith [height_lt_of_isLensProfile H hc hone hzero]
  have hT₀ : T₀.figure = figureWithin (datumData D ((P.system hh hB).map η he')
        (bookExponent w (bindingExponent w (classEdge w)))).innerFigure
        (⋃ i, Φ i '' {y | y.1 ∈ openRounded (π i.label)})ᶜ ⊔
      ⨆ i, (Xl i).graph.figure.map (lensRead P κ (K i) ∘ jX i) := by
    refine hΦ.figure_seamJoin hV (σ := fun g => (A g).triangulation) hWc hgl hplace hlev G₁ G'
      hgll hsl hfl₁ hfl₂ hjl₁ hjl₂
      (fun i x hx => ⟨(hreg' i x hx).1.mdifferentiableAt (by simp), (hreg' i x hx).2.2.1⟩)
      G₀ F₁ T₀ ?_ hsup h₁ h₂ ?_
    · exact hF₁.trans (congrArg _ (funext fun i => (hG₁ i).symm))
    · rw [hG₀, innerFigure_map_datumData hΦ H hc hcF hzero hT hℓ hχ hκh hB Ch.straightening
        (he := he') hWc hlev hJ D hrad hbd hreg (fun i => (A (π i.label)).isRegular) hjf hjβ
        (bookExponent w (bindingExponent w (classEdge w))) fun i => v (π i.label)]
      exact congrArg _ (iSup_congr fun i => congrArg (BordismFigure.map _) (hG' i).symm)
  have hdiag := fun col : Fin P.m → TensorCat.SimpleClass C =>
    exists_regionsDiagram hC.1.2 E ht₂.2 (r := q) (g := fun t => π (e t).label)
      (a := fun t => a (e t)) (fun t => hL.le (e t)) (fun t => (ha (e t)).1)
      (fun t => (ha (e t)).2) (fun t t' htt => hsep _ _ (he htt))
      (fun t => hδ (π (e t).label)) (fun t => hK₀ (π (e t).label)) (fun t => hW (e t))
      (fun t => E₀ (e t)) (fun t => (hR (e t)).lt) D.T
      (fun s => (col (ec'.symm (Component.mk w s))).out)
      (P.seamColour hh hB he' (datumData D ((P.system hh hB).map η he')
        (bookExponent w (bindingExponent w (classEdge w)))) fun a => (col (ec'.symm a)).out)
      (by rintro (i | s) <;> rfl) (fun t => F₀ (e t))
      (fun t => (hR (e t)).compact.choose_spec.1) (fun t => (hR (e t)).compact.choose_spec.2.1)
      (fun t => (hR (e t)).compact.choose_spec.2.2) (fun t => D₀ (e t) _)
      (fun t => (hR (e t)).figure _)
  choose Ed hEd hEdv using hdiag
  have hEdf : ∀ col, (Ed col).figure =
      (spareStrands hL (Icc t₂ E.margin) (fun _ => D.T) ⊔ ⨆ i, F i).map (seamBox E t₂) ⊔
        slotLines (P.seamColour hh hB he' (datumData D ((P.system hh hB).map η he')
          (bookExponent w (bindingExponent w (classEdge w)))) fun a => (col (ec'.symm a)).out) := by
    intro col
    rw [hEd col, ← e.iSup_comp (g := F)]
    refine congrArg (fun x => (x ⊔ ⨆ t, F (e t)).map (seamBox E t₂) ⊔ _) ?_
    exact le_antisymm
      (iSup_le fun x => le_iSup_of_le ⟨x.1, fun i hi => by
        obtain ⟨t, rfl⟩ := e.surjective i
        exact x.2 t hi⟩ le_rfl)
      (iSup_le fun x => le_iSup_of_le ⟨x.1, fun t => x.2 (e t)⟩ le_rfl)
  obtain ⟨hw, hval⟩ := HN hΦ hcF hκc Xl jX inv T' F
    (fun i x hx => by rw [hKW i]; exact hreg' i x hx)
    (fun i p hp => by rw [hKW i] at hp ⊢; exact hinv i p hp) hdiff hfig
    (fun i p hp => ⟨mem_iUnion.2 ⟨i, hZ i t₂ E.margin p hp⟩, by
      rw [hKW i]; exact hpts i p hp⟩) T₀ X.weight hT₀ Ed hEdf
  exact ⟨_, hval, fun col pre post hWd hlen => hEdv col (hw col) pre post hWd hlen⟩

end FurtherProofs.Orbifold

end
