/-
Closed ribbon diagrams with all their ribbons reversed.
-/
import Canon.Lemmas.CGP.ReversedRibbons.Evaluation
import Canon.Lemmas.RibbonDiagram.DeformationMoves
import Canon.Lemmas.RibbonGraph.EvalLaws.Relabel

/-!
# Closed ribbon diagrams with reversed ribbons

Let `F : C ⥤ D` be a monoidal functor, and let `c V` be an object of `D` whose dual is isomorphic to
`F.obj V`, for every object `V` of `C`.  All ribbons of a closed ribbon diagram coloured by `C` are
reversed, and `V` is replaced by `c V`.  The coupons stay where they are, and their colours become
the images under `F`.  Deformations are carried along.

## Main definitions

* `CGP.ReversedRibbons.reverseWith`: a closed diagram with all its ribbons reversed and with new
  colours.
* `CGP.ReversedRibbons.reverse`: a closed diagram with all its ribbons reversed.

## Main results

* `CGP.ReversedRibbons.strandFigure_reverse`: its ribbons.
* `CGP.ReversedRibbons.isDeformableTo_reverse`: deformations are carried along.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff

noncomputable section

namespace CGP.ReversedRibbons

/-- A ribbon graph with all its ribbons reversed: an annulus is run backwards, the other ribbons are
run as before and have the opposite directions. -/
def reverseGraph (Γ : RibbonGraphB) : RibbonGraphB :=
  { Γ with dir := fun r => Γ.annular r == Γ.dir r }

section Rows

variable {C : Type u} {D : Type u'} (c : C → D)

/-- A signed colour with the opposite sign and the colour replaced. -/
def turnEnd (a : C × Bool) : D × Bool := (c a.1, !a.2)

/-- A turned row of single colours. -/
theorem turnRow_listRow : ∀ l : List (C × Bool),
    (turnRow c).obj (listRow l) = listRow (l.map (turnEnd c))
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => congrArg (FreeMonoidalCategory.tensor (.of (turnEnd c a)))
      (turnRow_listRow (b :: l))

/-- The signed colours at a coupon of a reversed graph. -/
theorem legEnds_reverseGraph (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (k : Fin Γ.coupons)
    (top : Bool) : legEnds (reverseGraph Γ) (fun r => c (col r)) k top =
      (legEnds Γ col k top).map (turnEnd c) := by
  unfold legEnds
  rw [List.map_map]
  refine List.map_congr_left fun b hb => Prod.ext rfl ?_
  have h : Γ.annular b.1 = false := Bool.eq_false_iff.2 fun h => Γ.annular_not_leg _ _ _ _ h hb
  change ((b.2 == (Γ.annular b.1 == Γ.dir b.1)) == !top) = !((b.2 == Γ.dir b.1) == !top)
  rw [h]
  cases b.2 <;> cases Γ.dir b.1 <;> cases top <;> rfl

end Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D] [BraidedCategory D]
  {θD : 𝟭 D ≅ 𝟭 D} (hθD : TensorCat.IsRibbon θD) (F : C ⥤ D) [F.Monoidal] {c : C → D}
  (ι : ∀ V, F.obj V ≅ (c V)ᘁ)

/-- The colour of a coupon whose ribbons are reversed. -/
def turnHom {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
    RibbonDiagramB.obj ((turnRow c).obj X) ⟶ RibbonDiagramB.obj ((turnRow c).obj Y) :=
  (rowIso hθD F ι X).inv ≫ F.map f ≫ (rowIso hθD F ι Y).hom

/-- Coupons with the same legs and the same colour have the same colour after reversing. -/
theorem arrow_turnHom_congr {l l' m m' : List (C × Bool)}
    {f : RibbonDiagramB.obj (listRow l) ⟶ RibbonDiagramB.obj (listRow m)}
    {f' : RibbonDiagramB.obj (listRow l') ⟶ RibbonDiagramB.obj (listRow m')}
    (hl : l = l') (hm : m = m') (h : Arrow.mk f = Arrow.mk f') :
    Arrow.mk (turnHom hθD F ι f) = Arrow.mk (turnHom hθD F ι f') := by
  subst hl hm
  rw [Arrow.mk_injective _ _ h]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory D] in
/-- The object of a base of a coupon of a reversed graph. -/
theorem baseColour_reverseGraph (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (k : Fin Γ.coupons)
    (top : Bool) : (reverseGraph Γ).baseColour (fun r => c (col r)) k top =
      RibbonDiagramB.obj ((turnRow c).obj (listRow (legEnds Γ col k top))) := by
  rw [turnRow_listRow, ← legEnds_reverseGraph]
  exact baseColour_eq_obj (reverseGraph Γ) _ k top

/-- The colouring of a reversed graph. -/
def reverseColouring (Γ : RibbonGraphB) (K : Γ.Colouring C) : (reverseGraph Γ).Colouring D where
  ribbon r := c (K.ribbon r)
  coupon k := eqToHom (baseColour_reverseGraph Γ K.ribbon k false) ≫
    turnHom hθD F ι (eqToHom (baseColour_eq_obj Γ K.ribbon k false).symm ≫ K.coupon k ≫
      eqToHom (baseColour_eq_obj Γ K.ribbon k true)) ≫
    eqToHom (baseColour_reverseGraph Γ K.ribbon k true).symm

/-- The colour of a coupon of a reversed graph, as an arrow. -/
theorem arrow_reverseColouring (Γ : RibbonGraphB) (K : Γ.Colouring C) (k : Fin Γ.coupons) :
    Arrow.mk ((reverseColouring hθD F ι Γ K).coupon k) =
      Arrow.mk (turnHom hθD F ι (eqToHom (baseColour_eq_obj Γ K.ribbon k false).symm ≫
        K.coupon k ≫ eqToHom (baseColour_eq_obj Γ K.ribbon k true))) :=
  arrow_eqToHom_conj _ _ _

/-- A closed ribbon diagram with all its ribbons reversed and with the colouring `k`. -/
def reverseWith {K : Type*} [Category K] [MonoidalCategory K] [RightRigidCategory K]
    (T : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (k : (reverseGraph T.graph).Colouring K) :
    Diagram (Boundary.empty : Boundary K) Boundary.empty where
  graph := reverseGraph T.graph
  colouring := k
  strand r s := T.strand r (flipParam (T.graph.annular r) s)
  framing r s := T.framing r (flipParam (T.graph.annular r) s)
  plaque := T.plaque
  boundary_covered top a ha := by
    cases top <;> exact absurd ha (notMem_empty a)
  plaque_upward := T.plaque_upward
  strand_contDiff r := (T.strand_contDiff r).comp (contDiff_flipParam _)
  framing_contDiff r := (T.framing_contDiff r).comp (contDiff_flipParam _)
  plaque_contDiff := T.plaque_contDiff
  framing_independent r s hs := by
    have h := LinearIndependent.pair_iff.1 (T.framing_independent r
      (flipParam (T.graph.annular r) s) (flipParam_mem_Icc hs))
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [deriv_comp_flipParam, smul_smul] at hab
    exact ⟨(mul_eq_zero.1 (h _ _ hab).1).resolve_right (outward_ne_zero _), (h _ _ hab).2⟩
  plaque_immersion := T.plaque_immersion
  annular_periodic r hr := by
    have h : T.graph.annular r = true := hr
    simp only [h, flipParam_true]
    exact ⟨(T.annular_periodic r hr).1.const_sub 1, (T.annular_periodic r hr).2.const_sub 1⟩
  strand_injective r r' s s' hs hs' h := by
    obtain ⟨rfl, h | ⟨ha, h⟩⟩ := T.strand_injective r r' _ _ (flipParam_mem_Icc hs)
      (flipParam_mem_Icc hs') h
    · exact ⟨rfl, Or.inl (by rw [← flipParam_flipParam (T.graph.annular r) s, h,
        flipParam_flipParam])⟩
    · refine ⟨rfl, Or.inr ⟨ha, ?_⟩⟩
      rw [ha, flipParam_true, flipParam_true] at h
      rw [← h, abs_sub_comm]
      congr 1
      ring
  plaque_injective := T.plaque_injective
  strand_plaque r k s q hs hq h := by
    obtain ⟨e, top, hl, h1, h2⟩ := T.strand_plaque r k _ q (flipParam_mem_Icc hs) hq h
    have ha : T.graph.annular r = false := T.annular_eq_false_of_mem_legs hl
    rw [ha, flipParam_false] at h1
    exact ⟨e, top, hl, h1, h2⟩
  legs_attached k top := by
    obtain ⟨xs, h1, h2, h3⟩ := T.legs_attached k top
    refine ⟨xs, h1, h2, ((List.forall₂_and_left
      (p := fun b : Fin T.graph.ribbons × Bool => T.graph.annular b.1 = false) _ _).2
      ⟨fun b hb => T.annular_eq_false_of_mem_legs hb, h3⟩).imp fun b x ⟨ha, h⟩ => ?_⟩
    simpa only [ha, flipParam_false] using h
  strand_mem_openCube r s hs h :=
    T.strand_mem_openCube r _ (flipParam_mem_Icc hs) fun _ he =>
      absurd he (not_isFree_of_closed T _)
  plaque_mem_openCube := T.plaque_mem_openCube
  free_end b hb := absurd hb (not_isFree_of_closed T b)

/-- A closed ribbon diagram with all its ribbons reversed and their colours replaced. -/
def reverse (T : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    Diagram (Boundary.empty : Boundary D) Boundary.empty :=
  reverseWith T (reverseColouring hθD F ι T.graph T.colouring)

variable {T T' : Diagram (Boundary.empty : Boundary C) Boundary.empty}

/-- A point of a reversed ribbon. -/
theorem strandPoint_reverseWith {K : Type*} [Category K] [MonoidalCategory K] [RightRigidCategory K]
    (k : (reverseGraph T.graph).Colouring K) (r : Fin T.graph.ribbons) (s a b e : ℝ) :
    ((reverseWith T k).strand r s,
      (a * outward ((reverseWith T k).graph.dir r)) • deriv ((reverseWith T k).strand r) s,
      b • (reverseWith T k).framing r s + e • deriv ((reverseWith T k).strand r) s,
      (reverseWith T k).colouring.ribbon r) =
    (T.strand r (flipParam (T.graph.annular r) s),
      -((a * outward (T.graph.dir r)) • deriv (T.strand r) (flipParam (T.graph.annular r) s)),
      b • T.framing r (flipParam (T.graph.annular r) s) + (e * outward (!T.graph.annular r)) •
        deriv (T.strand r) (flipParam (T.graph.annular r) s), k.ribbon r) := by
  have h : outward (T.graph.annular r == T.graph.dir r) * outward (!T.graph.annular r) =
      -outward (T.graph.dir r) := by
    cases T.graph.annular r <;> cases T.graph.dir r <;> simp [outward]
  have h' : deriv ((reverseWith T k).strand r) s = outward (!T.graph.annular r) •
      deriv (T.strand r) (flipParam (T.graph.annular r) s) := deriv_comp_flipParam _ _ _
  rw [h', smul_smul, smul_smul, mul_assoc]
  change (_, (a * (outward (T.graph.annular r == T.graph.dir r) * _)) • _, _, _) = _
  rw [h, mul_neg, neg_smul]
  rfl

/-- A point of a ribbon of the reversed diagram with replaced colours. -/
theorem strandPoint_reverse (r : Fin T.graph.ribbons) (s a b e : ℝ) :
    ((reverse hθD F ι T).strand r s,
      (a * outward ((reverse hθD F ι T).graph.dir r)) • deriv ((reverse hθD F ι T).strand r) s,
      b • (reverse hθD F ι T).framing r s + e • deriv ((reverse hθD F ι T).strand r) s,
      (reverse hθD F ι T).colouring.ribbon r) =
    (T.strand r (flipParam (T.graph.annular r) s),
      -((a * outward (T.graph.dir r)) • deriv (T.strand r) (flipParam (T.graph.annular r) s)),
      b • T.framing r (flipParam (T.graph.annular r) s) + (e * outward (!T.graph.annular r)) •
        deriv (T.strand r) (flipParam (T.graph.annular r) s), c (T.colouring.ribbon r)) :=
  strandPoint_reverseWith (reverseColouring hθD F ι T.graph T.colouring) r s a b e

/-- The ribbons of a reversed diagram are those of the diagram with opposite directions and new
colours. -/
theorem mem_strandFigure_reverseWith_iff {K : Type*} [Category K] [MonoidalCategory K]
    [RightRigidCategory K] {k : (reverseGraph T.graph).Colouring K}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × K} :
    z ∈ (reverseWith T k).strandFigure ↔ ∃ r, z.1 ∈ T.strand r '' Icc 0 1 ∧
      z.2.2.2 = k.ribbon r ∧ (z.1, -z.2.1, z.2.2.1, T.colouring.ribbon r) ∈ T.strandFigure := by
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, e, hz⟩
    obtain rfl := hz.trans (strandPoint_reverseWith k r s a b e)
    exact ⟨r, ⟨_, flipParam_mem_Icc hs, rfl⟩, rfl, r, _, flipParam_mem_Icc hs, a, ha, b, hb, _,
      Prod.ext rfl (Prod.ext (neg_neg _) rfl)⟩
  · rintro ⟨r, ⟨s, hs, hz⟩, hk, r', s', hs', a, ha, b, hb, e, h⟩
    obtain ⟨rfl, -⟩ := T.strand_injective r r' s s' hs hs' (hz.trans (congrArg Prod.fst h))
    refine ⟨r, flipParam (T.graph.annular r) s', flipParam_mem_Icc hs', a, ha, b, hb,
      e * outward (!T.graph.annular r), Eq.trans ?_ (strandPoint_reverseWith k r _ a b _).symm⟩
    rw [flipParam_flipParam, mul_assoc, outward_mul_self, mul_one]
    exact Prod.ext (congrArg (·.1) h) (Prod.ext (neg_eq_iff_eq_neg.1 (congrArg (·.2.1) h))
      (Prod.ext (congrArg (·.2.2.1) h) hk))

/-- The reversed diagram has the same ribbons with opposite directions and replaced colours. -/
theorem strandFigure_reverse : (reverse hθD F ι T).strandFigure =
    (fun z => (z.1, -z.2.1, z.2.2.1, c z.2.2.2)) '' T.strandFigure := by
  refine Set.ext fun z => mem_strandFigure_reverseWith_iff.trans ⟨fun ⟨r, _, hk, hz⟩ =>
    ⟨_, hz, Prod.ext rfl (Prod.ext (neg_neg _) (Prod.ext rfl hk.symm))⟩, ?_⟩
  rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
  exact ⟨r, ⟨s, hs, rfl⟩, rfl, r, s, hs, a, ha, b, hb, e, Prod.ext rfl (Prod.ext (neg_neg _) rfl)⟩

/-- Diagrams with one figure have reversed diagrams with one figure. -/
theorem figure_reverse_congr (h : T.figure = T'.figure) :
    (reverse hθD F ι T).figure = (reverse hθD F ι T').figure := by
  refine Prod.ext ?_ ?_
  · exact (strandFigure_reverse hθD F ι).trans ((congrArg _ (congrArg Prod.fst h)).trans
      (strandFigure_reverse hθD F ι).symm)
  have key : ∀ {W X : Diagram (Boundary.empty : Boundary C) Boundary.empty},
      W.figure = X.figure → (reverse hθD F ι W).figure.2 ⊆ (reverse hθD F ι X).figure.2 := by
    rintro W X h _ ⟨k, rfl⟩
    refine ⟨Diagram.couponEquiv h k, Prod.ext (funext fun q => ?_) ?_⟩
    · exact Diagram.plaque_couponEquiv h k q.2
    · refine (arrow_reverseColouring hθD F ι _ _ _).trans (Eq.trans ?_
        (arrow_reverseColouring hθD F ι _ _ _).symm)
      have hl : ∀ top, legEnds X.graph X.colouring.ribbon (Diagram.couponEquiv h k) top =
          legEnds W.graph W.colouring.ribbon k top := by
        intro top
        unfold legEnds
        rw [Diagram.legs_couponEquiv h k top, List.map_map]
        exact List.map_congr_left fun b hb => Prod.ext (Diagram.ribbon_ribbonEquiv h b.1)
          (Diagram.upward_baseMap h (W.annular_eq_false_of_mem_legs hb) _)
      refine arrow_turnHom_congr hθD F ι (hl false) (hl true) ?_
      exact (arrow_eqToHom_conj _ _ _).trans ((Diagram.arrow_couponEquiv h k).trans
        (arrow_eqToHom_conj _ _ _).symm)
  exact (key h).antisymm (key h.symm)

/-- The data of a reversed diagram. -/
def reverseData (x : Σ Γ : RibbonGraphB, Γ.Colouring C ×
    (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) :
    Σ Γ : RibbonGraphB, Γ.Colouring D ×
      (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
        (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) :=
  ⟨reverseGraph x.1, reverseColouring hθD F ι x.1 x.2.1,
    fun r s => x.2.2.1 r (flipParam (x.1.annular r) s),
    fun r s => x.2.2.2.1 r (flipParam (x.1.annular r) s), x.2.2.2.2⟩

/-- A deformation step is carried along. -/
theorem isDeformationStep_reverse (h : T.IsDeformationStep T') :
    (reverse hθD F ι T).IsDeformationStep (reverse hθD F ι T') := by
  obtain ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩ := h
  have hs (f : Bool) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, flipParam f p.2) :=
    contDiff_fst.prodMk ((contDiff_flipParam f).comp contDiff_snd)
  have hm (f : Bool) : MapsTo (fun p : ℝ × ℝ => (p.1, flipParam f p.2)) (Icc (0 : ℝ) 1 ×ˢ univ)
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
  refine ⟨fun r p => γ r (p.1, flipParam (T.graph.annular r) p.2),
    fun r p => ν r (p.1, flipParam (T.graph.annular r) p.2), κ,
    fun r => (hγ r).comp (hs _).contDiffOn (hm _), fun r => (hν r).comp (hs _).contDiffOn (hm _),
    hκ, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨S, hSt⟩ := hS t ht
    exact ⟨reverse hθD F ι S, congrArg (reverseData hθD F ι) hSt⟩
  · exact congrArg (reverseData hθD F ι) h0
  · exact congrArg (reverseData hθD F ι) h1

/-- **Deformations are carried along.** -/
theorem isDeformableTo_reverse (h : T.IsDeformableTo T') :
    (reverse hθD F ι T).IsDeformableTo (reverse hθD F ι T') := by
  induction h with
  | rel x y h =>
    exact .rel _ _ (h.imp (figure_reverse_congr hθD F ι) (isDeformationStep_reverse hθD F ι))
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

end CGP.ReversedRibbons
