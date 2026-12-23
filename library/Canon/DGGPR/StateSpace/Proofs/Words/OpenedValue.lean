import Canon.DGGPR.StateSpace.Proofs.Words.Opened
import Canon.DGGPR.StateSpace.Proofs.Words.ValueExchange
import Canon.Lyubashenko.Proofs.Bichrome.GraphValue
import Canon.Lyubashenko.Proofs.Bichrome.StrandColours

/-!
# The value of closed graphs in space with readable coupons

A closed graph in space whose coupons are read as natural families of plain words, with a strand of
a given kind, has a word that is opened to a closed plain word. The value of the plain word is the
value of the graph and depends only on its isotopy class.

## Main definitions

* `DGGPR.IsReadableGraph`: closed graphs with readable coupons.
* `DGGPR.openedValue`: the value of a closed graph.

## Main results

* `DGGPR.openedValue_eq`: it is that of every plain word in the place of a word of the graph.
* `DGGPR.openedValue_eq_of_isIsotopic`: isotopic graphs have one value.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Canon.Skein Canon.Skein.RibbonLevel
open Lyubashenko.Contraction Lyubashenko.Bichrome
open scoped Manifold ContDiff

noncomputable section

namespace DGGPR

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Readable

variable {red base : C → Prop} (J : ∀ ⦃s t : List (TangleEnd C)⦄, Box C s t →
  List (TangleEnd C) → List (Sl C)) (R : Exchange (Box C) red base)

/-- Every coupon of the graph is read as a natural family, and some strand is based. -/
def IsReadableGraph (G : ClosedGraph C) : Prop :=
  (∀ c, IsFamily R (G.1.label c).bottom (G.1.label c).top (J (G.1.label c).box)) ∧
    ∃ e : G.1.Strand, base (G.1.strandColour e)

variable {J R} {G G' : ClosedGraph C}

/-- The words of the drawings of a readable graph are readable. -/
theorem IsReadableGraph.isReadable (hG : IsReadableGraph J R G) {d : ClosedRibbonGraphDiagram C}
    (hd : IsDrawing (RibbonPicture.ofGraph G.1) d) : IsReadable J R d.slices :=
  fun x hx _ _ box hgen =>
    hd.forall_couponLabel (fun l => IsFamily R l.bottom l.top (J l.box)) hG.1 x hx box hgen

/-- The words of the drawings of a readable graph can be opened. -/
theorem IsReadableGraph.exists_isOpened (hG : IsReadableGraph J R G)
    {d : ClosedRibbonGraphDiagram C} (hd : IsDrawing (RibbonPicture.ofGraph G.1) d) :
    ∃ Z, IsOpened J R d.slices Z := by
  obtain ⟨-, e, he⟩ := id hG
  obtain ⟨x, hx, a, ha, hae⟩ := exists_end_of_isDrawing hd e
  exact DGGPR.exists_isOpened d.isPath (hG.isReadable hd) he (hae ▸ occurs_of_mem d.isPath hx ha)

/-- Readability depends on the isotopy class alone. -/
theorem IsReadableGraph.of_isIsotopic (h : G.IsIsotopic G') (hG : IsReadableGraph J R G) :
    IsReadableGraph J R G' := by
  classical
  obtain ⟨hc, e, he⟩ := hG
  refine ⟨fun c => ?_, ?_⟩
  · by_contra hne
    have := prod_coupons_isotopic (fun l : CouponLabel C (CouponColour C) =>
      if IsFamily R l.bottom l.top (J l.box) then 1 else 0) (A := ℕ) h
    rw [Finset.prod_eq_one fun c _ => if_pos (hc c),
      Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hne)] at this
    exact one_ne_zero this
  · obtain ⟨eL, eE, hcol⟩ := h.exists_strandEquiv
    exact ⟨Equiv.sumCongr eL eE e, by rwa [hcol]⟩

/-- Graphs carried onto one graph are readable together. -/
theorem IsReadableGraph.of_isCarriedBy {M : Type*} [TopologicalSpace M]
    [ChartedSpace RibbonTangle.Space M] [IsManifold (𝓡 3) ∞ M] {f g : RibbonTangle.Space → M}
    {X : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M}
    (hf : EmbeddedRibbonGraph.IsCarriedBy f G.1 X) (hg : EmbeddedRibbonGraph.IsCarriedBy g G'.1 X)
    (hG : IsReadableGraph J R G) : IsReadableGraph J R G' := by
  obtain ⟨aL, aE, aC, haL, haE, haC, -⟩ := hf
  obtain ⟨bL, bE, bC, hbL, hbE, hbC, -⟩ := hg
  obtain ⟨hc, e, he⟩ := hG
  refine ⟨fun c => ?_, Equiv.sumCongr (aL.trans bL.symm) (aE.trans bE.symm) e, ?_⟩
  · rw [← hbC c, ← aC.apply_symm_apply (bC c), haC]
    exact hc _
  · suffices h : G'.1.strandColour (Equiv.sumCongr (aL.trans bL.symm) (aE.trans bE.symm) e) =
        G.1.strandColour e by rwa [h]
    rcases e with i | i
    · exact (hbL _).symm.trans ((congrArg X.loopColour (bL.apply_symm_apply _)).trans (haL i))
    · exact (hbE _).symm.trans ((congrArg X.edgeColour (bE.apply_symm_apply _)).trans (haE i))

/-- Loops of any colours may be added to a readable graph. -/
theorem IsReadableGraph.withLoops (hG : IsReadableGraph J R G)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (c : Fin L.numComponents → C)
    (hd : Disjoint L.image G.1.image) : IsReadableGraph J R (RibbonValue.withLoops G L c hd) := by
  obtain ⟨hc, e, he⟩ := hG
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases j with j | j
    · exact j.elim0
    · have h : (RibbonValue.withLoops G L c hd).1.label (finSumFinEquiv (.inr j)) =
          G.1.label j := by
        simp [RibbonValue.withLoops, EmbeddedRibbonGraph.union]
      exact h ▸ hc j
  · rcases e with i | i
    · exact ⟨.inl (Fin.natAdd _ i), by
        simpa [RibbonValue.withLoops, EmbeddedRibbonGraph.union,
          EmbeddedRibbonGraph.strandColour] using he⟩
    · exact ⟨.inr (Fin.natAdd _ i), by
        simpa [RibbonValue.withLoops, EmbeddedRibbonGraph.union,
          EmbeddedRibbonGraph.strandColour] using he⟩

/-- The graph without the added loops is readable if these are not based. -/
theorem IsReadableGraph.of_withLoops {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {c : Fin L.numComponents → C} {hd : Disjoint L.image G.1.image}
    (hG : IsReadableGraph J R (RibbonValue.withLoops G L c hd)) (hc : ∀ i, ¬ base (c i)) :
    IsReadableGraph J R G := by
  obtain ⟨h, e, he⟩ := hG
  refine ⟨fun j => ?_, ?_⟩
  · have e' : (RibbonValue.withLoops G L c hd).1.label (finSumFinEquiv (.inr j)) =
        G.1.label j := by
      simp [RibbonValue.withLoops, EmbeddedRibbonGraph.union]
    exact e' ▸ h (finSumFinEquiv (.inr j))
  · rcases strandColour_withLoops e with ⟨i, hi⟩ | ⟨e₀, h₀⟩
    exacts [(hc i (hi ▸ he)).elim, ⟨e₀, h₀ ▸ he⟩]

/-- A graph whose word can be opened has a based strand. -/
theorem IsOpened.exists_strand {d : ClosedRibbonGraphDiagram C} {Z : List (Sl C)}
    (hZ : IsOpened J R d.slices Z) (hd : IsDrawing (RibbonPicture.ofGraph G.1) d) :
    ∃ e : G.1.Strand, base (G.1.strandColour e) := by
  obtain ⟨b, a, m, -, -, e, hb, -, ⟨c, hc, hcb⟩, -⟩ := hZ
  obtain ⟨x, hx, z, hz, hzc⟩ := (mem_or_occurs_of_mem hb hc).resolve_left List.not_mem_nil
  obtain ⟨s, hs⟩ := hd.exists_strandColour_eq (e ▸ List.mem_append_left _ hx)
    (List.mem_append_right x.src hz)
  exact ⟨s, by rwa [hs, hzc]⟩

/-- A graph drawn by a readable word that can be opened is readable. -/
theorem isReadableGraph_of_isDrawing {d : ClosedRibbonGraphDiagram C} (hr : IsReadable J R d.slices)
    {Z : List (Sl C)} (hZ : IsOpened J R d.slices Z)
    (hd : IsDrawing (RibbonPicture.ofGraph G.1) d) : IsReadableGraph J R G := by
  classical
  refine ⟨fun c => ?_, hZ.exists_strand hd⟩
  by_contra hne
  let f : CouponLabel C (CouponColour C) → ℕ := fun l =>
    if IsFamily R l.bottom l.top (J l.box) then 1 else 0
  obtain ⟨S, hS, -, hprod⟩ := exists_coupons_of_isWordPicture f hd.2.1
  refine one_ne_zero (α := ℕ) ((List.prod_eq_one fun n hn => ?_).symm.trans (hprod.symm.trans
    (Finset.prod_eq_zero (i := (fun p => G.1.coupon c p, G.1.label c)) ((hS _).2
      ⟨⟨c, rfl⟩, ⟨0, by simp⟩, abs_le.1 ?_⟩) (if_neg hne))))
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    rw [sliceFactor]
    split
    · next s t box hgen => exact if_pos (hr x hx s t box hgen)
    · rfl
  · exact (hd.1 _ (.inr (Set.mem_iUnion₂.2 ⟨_, ⟨c, rfl⟩, Set.mem_range_self _⟩))).2.1

end Readable

variable [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (hj : IsRightDualCoend F j) (α : 𝟙_ C ⟶ F)
  (red : C → Prop) {I : ObjectProperty C} (hI : ModifiedTrace.IsIdeal I) {k : Type w} [Zero k]
  {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
  (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    t P (f ≫ g) = t Q (g ≫ f))
  (J : ∀ ⦃s t : List (TangleEnd C)⦄, Box C s t → List (TangleEnd C) → List (Sl C))

open Classical in
/-- **The value of a closed graph in space with readable coupons**: that of a plain word in the
place of the word of a drawing of an isotopic graph, and zero when there is none. -/
def openedValue (G : ClosedGraph C) : k :=
  if h : ∃ Z, IsOpened J (valueExchange hj α red hI ht)
      (exists_isIsotopic_isDrawing G).choose_spec.choose.slices Z then
    value j α red t h.choose
  else 0

variable {hj α red hI ht J}

/-- A plain word in the place of a closed word is admissible. -/
theorem IsOpened.isAdmissible {w Z : List (Sl C)}
    (h : IsOpened J (valueExchange hj α red hI ht) w Z) : IsAdmissible red I Z := by
  obtain ⟨b, a, m, X, Y, -, -, -, ⟨c, hc, hcr, hcI⟩, hX, hY, rfl⟩ := h
  refine ⟨isSeparated_append.2 ⟨isSeparated_iff.2 hX.plain.blue, isSeparated_iff.2 hY.plain.blue⟩,
    ?_⟩
  rcases exists_mem_ends (red := red) hX.plain.path hc hcr with ⟨d, hd, -⟩ | ⟨d, hd, hd'⟩
  · exact absurd hd List.not_mem_nil
  · exact ⟨d, by rw [nf_append]; exact List.mem_append_left _ hd, hd'.symm ▸ hcI⟩

/-- **The value of a readable graph** is that of every plain word in the place of the word of a
drawing of an isotopic graph. -/
theorem openedValue_eq {G G' : ClosedGraph C}
    (hG : IsReadableGraph J (valueExchange hj α red hI ht) G) (h : G.IsIsotopic G')
    {d : ClosedRibbonGraphDiagram C} (hd : IsDrawing (RibbonPicture.ofGraph G'.1) d)
    {Z : List (Sl C)} (hZ : IsOpened J (valueExchange hj α red hI ht) d.slices Z) :
    openedValue hj α red hI ht J G = value j α red t Z := by
  obtain ⟨hiso, hdraw⟩ := (exists_isIsotopic_isDrawing G).choose_spec.choose_spec
  have hG' := hG.of_isIsotopic hiso
  have hex := hG'.exists_isOpened hdraw
  rw [openedValue, dif_pos hex]
  exact (value_eq_of_rel (IsOpened.unique_of_equivalent (equivalent_of_isIsotopic_of_isDrawing
    (.trans _ _ _ (.symm _ _ hiso) h) hdraw hd) (hG'.isReadable hdraw) hex.choose_spec hZ)
    hex.choose_spec.isAdmissible).2

/-- **Isotopic readable graphs have one value.** -/
theorem openedValue_eq_of_isIsotopic {G G' : ClosedGraph C}
    (hG : IsReadableGraph J (valueExchange hj α red hI ht) G) (h : G.IsIsotopic G') :
    openedValue hj α red hI ht J G = openedValue hj α red hI ht J G' := by
  obtain ⟨T, d, hiso, hd⟩ := exists_isIsotopic_isDrawing G'
  have hG' := hG.of_isIsotopic h
  obtain ⟨Z, hZ⟩ := (hG'.of_isIsotopic hiso).exists_isOpened hd
  rw [openedValue_eq hG (.trans _ _ _ h hiso) hd hZ, openedValue_eq hG' hiso hd hZ]

end DGGPR

end
