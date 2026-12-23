/-
Two ribbon graphs in one bordism as one ribbon graph.
-/
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.Operations.Union
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Two graphs in one bordism

Two ribbon graphs in a bordism with free ends at parts of the marked points which together are
all, and whose neighbourhoods have disjoint images, together form a ribbon graph: their
juxtaposition in two copies of the bordism, folded onto one.

## Main definitions

* `DGGPR.DecoratedSurface.withMarks`: the surface with some of its marked points.
* `DGGPR.DecoratedSurface.unmarked`: the surface without its marked points.

## Main results

* `DGGPR.CobordismGraph.exists_union_of_marks`: the union of two graphs.
* `DGGPR.CobordismGraph.exists_union`: the case of one without free ends.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u}

/-- A decorated surface with some of its marked points. -/
abbrev DecoratedSurface.withMarks (S : DecoratedSurface C) (A : Set (MarkedPoint C S.surface))
    (hA : A ⊆ S.marks) : DecoratedSurface C where
  toExtendedSurface := S.toExtendedSurface
  marks := A
  finite_marks := S.finite_marks.subset hA
  injOn_pt := S.injOn_pt.mono hA

/-- A decorated surface without its marked points. -/
abbrev DecoratedSurface.unmarked (S : DecoratedSurface C) : DecoratedSurface C :=
  S.withMarks ∅ (empty_subset _)

/-- The two copies of a space onto one. -/
abbrev foldSum {X : Type} (x : X ⊕ X) : X :=
  Sum.elim id id x

theorem contMDiff_foldSum {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] :
    ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (foldSum : X ⊕ X → X) :=
  ContMDiff.sumElim contMDiff_id contMDiff_id

/-- The fold keeps the orientations. -/
theorem preservesAt_foldSum {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) 1 X]
    (o : Manifold.Orientation (𝓡∂ (2 + 1)) X) (x : X ⊕ X) :
    (o.sum o).PreservesAt o foldSum x := by
  rcases x with x | x
  · exact (Manifold.Orientation.preservesAt_comp_inl_iff o o o foldSum x).1 (o.preservesAt_id x)
  · exact (Manifold.Orientation.preservesAt_comp_inr_iff o o o foldSum x).1 (o.preservesAt_id x)

/-- A product end over a marked point of one of two copies, seen through the fold. -/
theorem IsProductEnd.fold {F : ClosedOrientedManifold 2} {X : Type}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)}
    {φ : ℝ × ℝ × ℝ → X ⊕ X} {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {p : MarkedPoint C F} {q : MarkedPoint C (F.sum F)} (hqp : q = p.inl ∨ q = p.inr)
    (h : IsProductEnd (Manifold.sumCollar c c) N φ top a q) :
    IsProductEnd c N (foldSum ∘ φ) top a p := by
  obtain ⟨hc, hs, g, k, U, δ, hU, haU, hδ, hk, hk', hlim, hg, hdg, hφ⟩ := h
  have hvec : mfderiv (𝓡 2) (𝓡 2) (Sum.elim id id : F.carrier ⊕ F.carrier → F.carrier) q.pt
      q.vec = p.vec ∧ Sum.elim id id q.pt = p.pt ∧ q.colour = p.colour ∧
      q.positive = p.positive := by
    have hfd : ContMDiff (𝓡 2) (𝓡 2) ∞ (Sum.elim id id : F.carrier ⊕ F.carrier → F.carrier) :=
      ContMDiff.sumElim contMDiff_id contMDiff_id
    have key : ∀ i : F.carrier → F.carrier ⊕ F.carrier, ContMDiff (𝓡 2) (𝓡 2) ∞ i →
        Sum.elim id id ∘ i = id → mfderiv (𝓡 2) (𝓡 2) i p.pt p.vec = p.vec →
        mfderiv (𝓡 2) (𝓡 2) (Sum.elim id id : F.carrier ⊕ F.carrier → F.carrier) (i p.pt)
          p.vec = p.vec := fun i hi hid hiv => by
      have hl := mfderiv_comp p.pt (hfd.mdifferentiableAt (x := i p.pt) (by simp))
        (hi.mdifferentiableAt (x := p.pt) (by simp))
      rw [hid, mfderiv_id] at hl
      refine Eq.trans ?_ (congrArg (fun L => L p.vec) hl).symm
      exact congrArg (mfderiv (𝓡 2) (𝓡 2) (Sum.elim id id : F.carrier ⊕ F.carrier → F.carrier)
        (i p.pt)) hiv.symm
    have hl : mfderiv (𝓡 2) (𝓡 2) (Sum.inl : F.carrier → F.carrier ⊕ F.carrier) p.pt p.vec =
        p.vec := by
      have e := Manifold.mfderiv_inl_comp (I₂ := 𝓡 2) (I := 𝓡 2) (M := F.carrier)
        (M' := F.carrier) (id : F.carrier → F.carrier) p.pt
      rw [mfderiv_id] at e
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) e
    have hr : mfderiv (𝓡 2) (𝓡 2) (Sum.inr : F.carrier → F.carrier ⊕ F.carrier) p.pt p.vec =
        p.vec := by
      have e := Manifold.mfderiv_inr_comp (I₂ := 𝓡 2) (I := 𝓡 2) (M := F.carrier)
        (M' := F.carrier) (id : F.carrier → F.carrier) p.pt
      rw [mfderiv_id] at e
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) e
    rcases hqp with rfl | rfl
    · exact ⟨key Sum.inl ContMDiff.inl rfl hl, rfl, rfl, rfl⟩
    · exact ⟨key Sum.inr ContMDiff.inr rfl hr, rfl, rfl, rfl⟩
  obtain ⟨hvec, hpt, hcol, hpos⟩ := hvec
  have hfold : ∀ y : F.carrier ⊕ F.carrier, ∀ u : EuclideanHalfSpace 1,
      foldSum (Manifold.sumCollar c c (u, y)) = c (u, Sum.elim id id y) := by
    rintro (y | y) u <;> rfl
  refine ⟨hc.trans hcol, hs.trans hpos, Sum.elim id id ∘ g, k, U, δ, hU, haU, hδ, hk, hk', hlim,
    (congrArg (Sum.elim id id) hg).trans hpt, ?_, fun q hq u hu => ⟨(hφ q hq u hu).1, ?_⟩⟩
  · have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := by
      by_contra hnd
      exact q.vec_ne_zero
        (hdg.symm.trans (congrArg (fun L => L a.2.1) (mfderiv_zero_of_not_mdifferentiableAt hnd)))
    have hfd : ContMDiff (𝓡 2) (𝓡 2) ∞ (Sum.elim id id : F.carrier ⊕ F.carrier → F.carrier) :=
      ContMDiff.sumElim contMDiff_id contMDiff_id
    refine (congrArg (fun L => L a.2.1)
      (mfderiv_comp a.1 (hfd.mdifferentiableAt (by simp)) hgd)).trans ?_
    refine (congrArg₂ (fun (y : F.carrier ⊕ F.carrier) (v : EuclideanSpace ℝ (Fin 2)) =>
      (mfderiv (𝓡 2) (𝓡 2) (Sum.elim id id : F.carrier ⊕ F.carrier → F.carrier) y v :
        EuclideanSpace ℝ (Fin 2))) hg hdg).trans ?_
    exact hvec
  · show foldSum (φ _) = _
    rw [(hφ q hq u hu).2]
    exact hfold _ _

namespace CobordismGraph

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- **Two graphs in one bordism.** Graphs with free ends at parts of the marked points which
together are all, with disjoint neighbourhoods, together form a graph. -/
theorem exists_union_of_marks {A₁ A₂ : Set (MarkedPoint C S.surface)}
    {B₁ B₂ : Set (MarkedPoint C S'.surface)} {hA₁ : A₁ ⊆ S.marks} {hA₂ : A₂ ⊆ S.marks}
    {hB₁ : B₁ ⊆ S'.marks} {hB₂ : B₂ ⊆ S'.marks} (hA : S.marks ⊆ A₁ ∪ A₂)
    (hB : S'.marks ⊆ B₁ ∪ B₂)
    (T₁ : CobordismGraph (S := S.withMarks A₁ hA₁) (S' := S'.withMarks B₁ hB₁) W)
    (T₂ : CobordismGraph (S := S.withMarks A₂ hA₂) (S' := S'.withMarks B₂ hB₂) W)
    (hd : ∀ h₁ h₂, ∀ a ∈ T₁.nhd, ∀ b ∈ T₂.nhd, T₁.chart h₁ a ≠ T₂.chart h₂ b) :
    ∃ T : CobordismGraph (S := S) (S' := S') W,
      T.figure.1 = T₁.figure.1 ∪ T₂.figure.1 ∧ T.figure.2 = T₁.figure.2 ∪ T₂.figure.2 := by
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  let J := T₁.juxtapose T₂ hδ
  have hinj : ∀ h, InjOn (foldSum ∘ J.chart h) J.nhd := by
    intro h q hq q' hq' e
    refine J.injOn_chart h hq hq' ?_
    rcases hq with hq | hq <;> rcases hq' with hq' | hq'
    · have l := T₁.juxtaposeChart_of_low T₂ h hq ⟨_, hq.2⟩
      have r := T₁.juxtaposeChart_of_low T₂ h hq' ⟨_, hq.2⟩
      have e' := ((congrArg foldSum l).symm.trans e).trans (congrArg foldSum r)
      exact l.trans ((congrArg Sum.inl e').trans r.symm)
    · have l := T₁.juxtaposeChart_of_low T₂ h hq ⟨_, hq.2⟩
      have r := T₁.juxtaposeChart_of_high T₂ h hq' ⟨_, hq'.2⟩
      have e' := ((congrArg foldSum l).symm.trans e).trans (congrArg foldSum r)
      exact (hd _ _ _ hq.2 _ hq'.2 e').elim
    · have l := T₁.juxtaposeChart_of_high T₂ h hq ⟨_, hq.2⟩
      have r := T₁.juxtaposeChart_of_low T₂ h hq' ⟨_, hq'.2⟩
      have e' := ((congrArg foldSum l).symm.trans e).trans (congrArg foldSum r)
      exact (hd _ _ _ hq'.2 _ hq.2 e'.symm).elim
    · have l := T₁.juxtaposeChart_of_high T₂ h hq ⟨_, hq.2⟩
      have r := T₁.juxtaposeChart_of_high T₂ h hq' ⟨_, hq.2⟩
      have e' := ((congrArg foldSum l).symm.trans e).trans (congrArg foldSum r)
      exact l.trans ((congrArg Sum.inr e').trans r.symm)
  let T : CobordismGraph (S := S) (S' := S') W :=
    { bottom := J.bottom
      top := J.top
      diagram := J.diagram
      nhd := J.nhd
      chart := fun h => foldSum ∘ J.chart h
      isOpen_nhd := J.isOpen_nhd
      support_subset_nhd := J.support_subset_nhd
      contMDiffOn_chart := fun h => contMDiff_foldSum.comp_contMDiffOn (J.contMDiffOn_chart h)
      injOn_chart := hinj
      preservesAt_chart := fun h q hq =>
        Manifold.Orientation.PreservesAt.comp (preservesAt_foldSum W.orientation _)
          (J.preservesAt_chart h q hq) (contMDiff_foldSum.mdifferentiableAt (by simp))
          (((J.contMDiffOn_chart h).contMDiffAt
            (J.isOpen_nhd.mem_nhds hq)).mdifferentiableAt (by simp))
      bottom_end := fun a ha => by
        obtain ⟨p, hp, h, hprod⟩ := J.bottom_end a ha
        rcases hp with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
        · exact ⟨p, hA₁ hp, h, hprod.fold (Or.inl rfl)⟩
        · exact ⟨p, hA₂ hp, h, hprod.fold (Or.inr rfl)⟩
      marks_bottom := fun p hp => by
        rcases hA hp with hp | hp
        · obtain ⟨a, ha, h, hprod⟩ := J.marks_bottom p.inl (Or.inl ⟨p, hp, rfl⟩)
          exact ⟨a, ha, h, hprod.fold (Or.inl rfl)⟩
        · obtain ⟨a, ha, h, hprod⟩ := J.marks_bottom p.inr (Or.inr ⟨p, hp, rfl⟩)
          exact ⟨a, ha, h, hprod.fold (Or.inr rfl)⟩
      top_end := fun a ha => by
        obtain ⟨p, hp, h, hprod⟩ := J.top_end a ha
        rcases hp with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
        · exact ⟨p, hB₁ hp, h, hprod.fold (Or.inl rfl)⟩
        · exact ⟨p, hB₂ hp, h, hprod.fold (Or.inr rfl)⟩
      marks_top := fun p hp => by
        rcases hB hp with hp | hp
        · obtain ⟨a, ha, h, hprod⟩ := J.marks_top p.inl (Or.inl ⟨p, hp, rfl⟩)
          exact ⟨a, ha, h, hprod.fold (Or.inl rfl)⟩
        · obtain ⟨a, ha, h, hprod⟩ := J.marks_top p.inr (Or.inr ⟨p, hp, rfl⟩)
          exact ⟨a, ha, h, hprod.fold (Or.inr rfl)⟩ }
  let fo : (W.sum W).carrier → W.carrier := foldSum
  have hmd : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
      fo x :=
    fun x => contMDiff_foldSum.mdifferentiableAt (by simp)
  have h1 : T.figure.1 = (J.figure.map fo).1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨h, w, hw, hc, rfl⟩ := (T.mem_figure_fst_iff z).1 hz
      exact ⟨pushPoint (J.chart h) w, (J.mem_figure_fst_iff _).2 ⟨h, w, hw, hc, rfl⟩,
        map_pushPoint w (hmd _) (J.mdifferentiableAt_chart h
          (J.support_subset_nhd ⟨J.diagram.mem_support_of_mem_figure_fst hw, hc⟩))⟩
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨h, w, hw, hc, rfl⟩ := (J.mem_figure_fst_iff z₀).1 hz₀
      exact (T.mem_figure_fst_iff _).2 ⟨h, w, hw, hc, (map_pushPoint w (hmd _)
        (J.mdifferentiableAt_chart h
          (J.support_subset_nhd ⟨J.diagram.mem_support_of_mem_figure_fst hw, hc⟩))).symm⟩
  have h2 : T.figure.2 = (J.figure.map fo).2 := Set.ext fun z =>
    (T.mem_figure_snd_iff z).trans (J.mem_figure_map_snd_iff fo z).symm
  have key : ∀ (G : BordismFigure C W.carrier) (i : W.carrier → (W.sum W).carrier),
      ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i → fo ∘ i = id →
      (G.map i).map fo = G := fun G i hi hid => by
    rw [BordismFigure.map_map_of_mem i fo G (fun _ _ => hi.mdifferentiableAt (by simp))
      (fun _ _ => hmd _), hid, BordismFigure.map_id_eq]
  refine ⟨T, ?_, ?_⟩
  · refine h1.trans ?_
    refine (congrArg (image _) (T₁.figure_juxtapose_fst T₂ hδ)).trans
      ((image_union _ _ _).trans ?_)
    exact congrArg₂ (· ∪ ·) (congrArg Prod.fst (key _ _ ContMDiff.inl rfl))
      (congrArg Prod.fst (key _ _ ContMDiff.inr rfl))
  · refine h2.trans ?_
    refine (congrArg (image _) (T₁.figure_juxtapose_snd T₂ hδ)).trans
      ((image_union _ _ _).trans ?_)
    exact congrArg₂ (· ∪ ·) (congrArg Prod.snd (key _ _ ContMDiff.inl rfl))
      (congrArg Prod.snd (key _ _ ContMDiff.inr rfl))

/-- A graph and one without free ends, with disjoint neighbourhoods, together form a graph. -/
theorem exists_union (T₁ : CobordismGraph (S := S) (S' := S') W)
    (T₂ : CobordismGraph (S := S.unmarked) (S' := S'.unmarked) W)
    (hd : ∀ h₁ h₂, ∀ a ∈ T₁.nhd, ∀ b ∈ T₂.nhd, T₁.chart h₁ a ≠ T₂.chart h₂ b) :
    ∃ T : CobordismGraph (S := S) (S' := S') W,
      T.figure.1 = T₁.figure.1 ∪ T₂.figure.1 ∧ T.figure.2 = T₁.figure.2 ∪ T₂.figure.2 :=
  exists_union_of_marks (A₁ := S.marks) (B₁ := S'.marks) (hA₁ := subset_rfl) (hB₁ := subset_rfl)
    subset_union_left subset_union_left T₁ T₂ hd

end CobordismGraph

end DGGPR

end
