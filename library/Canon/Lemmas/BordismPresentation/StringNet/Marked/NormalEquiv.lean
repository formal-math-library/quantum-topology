import Canon.Lemmas.BordismPresentation.StringNet.Marked.DiscSource
import Canon.Lemmas.BordismPresentation.StringNet.Marked.MarkedGerm
import Canon.Lemmas.BordismPresentation.StringNet.Marked.NormalMap
import Canon.Lemmas.BordismPresentation.StringNet.Marked.StraightBands
import Canon.Lemmas.BordismPresentation.StringNet.Marked.StraightFaces
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualClass

/-!
# String nets with marked points and their normal forms

The normal form of a dual graph with marked points at a small height is the class of its data.  So
the string nets in normal form on a surface with marked points are the drawn ones off the vertices
of the cell decomposition.

## Main definitions and results

* `BordismPresentation.StringNets.lineClass`: the class of a normal form with lines as sources.
* `BordismPresentation.StringNets.IsRecentred.hasMarkedGerm`: dual graphs are normal.
* `BordismPresentation.StringNets.markedRealise_bijective`: the two spaces are the same.
* `BordismPresentation.StringNets.IsRecentred.markedMk_eq`: the class is given by the normal form.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open _root_.StringNet (discSource walk boundaryWord)
open scoped Manifold

universe w s v u t

section Algebra

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {o : _root_.StringNet.Orientation M}
  {Y : F → Option (Center C)}

omit [RightRigidCategory C] [Preadditive C] in
/-- The strand from the marked point of a face is that of its boundary value. -/
theorem markLine_discColour (f : F) : markLine (discColour Y) f = discLine (Y f) := by
  rcases hy : Y f with _ | y
  · simp [markLine, hy, discLine]
  · simp [markLine, hy, discLine, discColour]

variable (base Y) in
/-- The class of the string net in normal form whose vertices start at lines. -/
noncomputable def lineClass (X : E → C)
    (ψ : ∀ f, lineObj (markLine (discColour Y) f) ⟶ boundaryWord M o base.1 X f) :
    _root_.StringNet.extendedSpace k C M o base.1 Y :=
  _root_.StringNet.extendedMk k M o base.1 Y X fun f =>
    (discLineMap (Y f) ≫ castLine (markLine_discColour f).symm) ≫ ψ f

/-- Morphisms slide along the strands. -/
theorem slidesAlong_lineClass : SlidesAlong o base.1 (lineClass k base Y) := fun X X' g ψ => by
  simp only [lineClass, ← Category.assoc]
  exact _root_.StringNet.extendedMk_slide g _

/-- The class is linear in every vertex. -/
theorem linearInFaces_lineClass : LinearInFaces k (lineClass (o := o) k base Y) :=
  fun X n a ψ f hoff h0 => by
    refine _root_.StringNet.sum_smul_extendedMk_eq_zero f a _ (fun i j f' hf' => ?_) ?_
    · rw [hoff i j f' hf']
    · simp only [← Linear.comp_smul, ← Preadditive.comp_sum, h0, Limits.comp_zero]

end Algebra

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {o : _root_.StringNet.Orientation M}
  {Y : F → Option (Center C)}

omit [Preadditive C] in
/-- **The colour of the vertex of a face**, bent at the line of its source, is the vertex. -/
theorem discLineMap_bend_centreColour {X : E → C}
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f) (f : F) {V : List (C × Bool)}
    (hV : boundaryWord M o base.1 X f = lineObj V)
    (e : faceEnds base o (discColour Y) X f = oppositeLine (markLine (discColour Y) f) ++ V) :
    (discLineMap (Y f) ≫ castLine (markLine_discColour f).symm) ≫
      linePairing.bend (markLine (discColour Y) f) rfl (centreColour ψ f ≫ castLine e) =
        ψ f ≫ eqToHom hV := by
  have key : ∀ (B : List (C × Bool)) (hB : B = discLine (Y f))
      (e : faceEnds base o (discColour Y) X f = oppositeLine B ++ V),
      (discLineMap (Y f) ≫ castLine hB.symm) ≫
        linePairing.bend B rfl (centreColour ψ f ≫ castLine e) = ψ f ≫ eqToHom hV := by
    rintro _ rfl e
    have h : centreColour ψ f ≫ castLine e = bendDisc (Y f) (ψ f) ≫
        eqToHom ((discTarget_boundaryWord o Y X f).trans (congrArg lineObj e)) :=
      (Category.assoc _ _ _).trans (congrArg (bendDisc (Y f) (ψ f) ≫ ·) (eqToHom_trans _ _))
    exact (congrArg₂ CategoryStruct.comp (Category.comp_id _)
      (congrArg (linePairing.bend (discLine (Y f)) rfl) h)).trans
        (discLineMap_bend (Y f) (ψ f) hV _)
  exact key _ (markLine_discColour f) e

variable {S : Type s} {Φ : Type*}

omit [PivotalCategoryB C] in
/-- Only the arcs on the unit interval matter for a graph with marked points. -/
theorem IsMarkedGraph.congr {P : Set S} {v v' : Φ → ℝ → S} {V : Φ → C} {G : GraphData C S}
    (h : IsMarkedGraph P v V G) (hv : ∀ f, EqOn (v f) (v' f) (Icc 0 1)) :
    IsMarkedGraph P v' V G where
  leg f := by
    obtain ⟨p, e, hp, hpe, hc, he, ε, hε, φ, h0, hm, hcont, hI, hφ⟩ := h.leg f
    exact ⟨p, e, hp.trans (hv f ⟨le_rfl, zero_le_one⟩), hpe, hc, he, ε, hε, φ, h0, hm, hcont, hI,
      fun t ht => (hφ t ht).trans (hv f ⟨ht.1, ht.2.trans hε.2⟩)⟩
  mem_range x hx hs := by
    obtain ⟨f, hf⟩ := h.mem_range x hx hs
    exact ⟨f, (hv f ⟨le_rfl, zero_le_one⟩).symm.trans hf⟩

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {Δ Δ' : CellDecomposition σ M base}

variable (k) in
/-- **Marked dual graphs are normal**: in polygons with moved centres the normal form of a dual
graph at a small height is the class of its data. -/
theorem IsRecentred.hasMarkedGerm (h : IsRecentred Δ Δ' cornerPoint) (hp : Δ'.point = Δ.point)
    (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f)) (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f) {G : ColouredGraph C σ univ}
    (hG : G.toGraphData = markedDualData Δ o X (discColour Y) (centreColour ψ)) :
    HasMarkedGerm Δ' (lineClass k base Y) G fun _ =>
      _root_.StringNet.extendedMk k M o base.1 Y X ψ := by
  have hmark : IsMarkedGraph (range Δ'.point) (slantArc Δ') (discColour Y) G.toGraphData := by
    rw [hG, hp]
    exact (isMarkedGraph_markedDualData Δ o X _ _).congr fun f t ht => h.markedArc_eq f ht
  obtain ⟨D₀, hD, -, H, -, hH, -⟩ := exists_isTrimmed (fun f f' e => hΦ e) hmark hmark
    isClosed_empty (empty_disjoint _) (agreeOutside_self G ∅)
  refine ⟨hmark, D₀, H, hD, hH, ?_⟩
  have hlow : cornerPoint.im < cornerPoint.re := by norm_num [cornerPoint]
  filter_upwards [h.eventually_isBandValue hG hD hH,
    h.eventually_isFaceValue cornerPoint_mem hlow (centreColour ψ)] with η hb hf
  have hflat : ∀ f, (walk M (base.1 f)).flatMap
      (sideWord o (fun e => [(X e, true)]) fun e => [(X e, false)]) =
      (walk M (base.1 f)).map fun d => (X (M.edge d), o.1 d) := fun f => by
    rw [List.map_eq_flatMap]
    exact congrArg (List.flatMap · _) (funext fun d => by
      cases h : o.1 d <;> simp [sideWord, h])
  have hends : ∀ f, faceEnds base o (discColour Y) X f = oppositeLine (markLine (discColour Y) f) ++
      (walk M (base.1 f)).map fun d => (X (M.edge d), o.1 d) := fun f => by
    rw [faceEnds, markEnds_eq_oppositeLine]
  have hends' : ∀ f, faceEnds base o (discColour Y) X f =
      oppositeLine (markLine (discColour Y) f) ++ (walk M (base.1 f)).flatMap
        (sideWord o (fun e => [(X e, true)]) fun e => [(X e, false)]) := fun f => by
    rw [hflat, hends]
  have hword : ∀ f, boundaryWord M o base.1 X f =
      lineObj ((walk M (base.1 f)).map fun d => (X (M.edge d), o.1 d)) := fun f =>
    listObj_map_eq (o := lineLetter) fun _ _ => rfl
  refine ⟨fun e => [(X e, true)], fun e => [(X e, false)], fun e => turnOn (X e, true),
    fun f => centreColour ψ f ≫ castLine (hends' f), hb, fun f => ?_, Eq.symm ?_⟩
  · rw [hG]
    exact (hf f).congr (hends' f) (comp_castLine_heq _ _).symm
  · have e : ∀ f, linePairing.bend (markLine (discColour Y) f) rfl
        (centreColour ψ f ≫ castLine (hends' f)) =
          linePairing.bend (markLine (discColour Y) f) rfl (centreColour ψ f ≫ castLine (hends f)) ≫
            castLine (hflat f).symm := fun f =>
      (linePairing.bend_castIso (hends' f) rfl _).trans
        ((linePairing.bend_target (hflat f) _ _).trans (congrArg (· ≫ castLine (hflat f).symm)
          (linePairing.bend_castIso (hends f) rfl _).symm))
    refine (congrArg (sidesValue o _ _ _ _) (funext e)).trans ((sidesValue_strands
      (slidesAlong_lineClass k) X hflat _ (fun f => _ ≫ eqToHom (hword f).symm)
        fun f => ⟨_, rfl⟩).trans
          (congrArg (_root_.StringNet.extendedMk k M o base.1 Y X) (funext fun f => ?_)))
    rw [← Category.assoc, discLineMap_bend_centreColour ψ f (hword f) (hends f), Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))

variable (k) in
/-- A linear function of the string nets with marked points that takes a graph to its normal form,
if that is the same at all small heights. -/
theorem IsRecentred.exists_germMap (hC : IsUnitCentral C) (h : IsRecentred Δ Δ' cornerPoint)
    (hp : Δ'.point = Δ.point) :
    ∃ χ : MarkedSpace k σ (range Δ.point) (markedArc Δ) (discColour Y) →ₗ[k]
        Germ (𝓝[>] (0 : ℝ)) (_root_.StringNet.extendedSpace k C M o base.1 Y),
      (∀ x : _root_.StringNet.extendedSpace k C M o base.1 Y,
        χ (markedRealise k Δ hΦ x) = ↑x) ∧
        ∀ G (z : ℝ → _root_.StringNet.extendedSpace k C M o base.1 Y),
          HasMarkedGerm Δ' (lineClass k base Y) G.1 z → χ (markedMk k G) = ↑z := by
  obtain ⟨χ, hχ⟩ := exists_markedGermMap (Δ := Δ') hC (slidesAlong_lineClass (o := o) (Y := Y) k)
    (linearInFaces_lineClass k) (fun f f' e => hΦ e) (congrArg range hp.symm) (markedArc Δ)
  refine ⟨χ, fun x => ?_, hχ⟩
  have hx : x ∈ Submodule.span k (range fun G : _root_.StringNet.ExtendedGraph C M o base.1 Y =>
      _root_.StringNet.extendedMk k M o base.1 Y G.1 G.2) := by
    rw [_root_.StringNet.span_range_extendedMk]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨X, ψ⟩, rfl⟩ := hx
    rw [markedRealise_mk, hχ _ _ (h.hasMarkedGerm k hp hΦ X ψ rfl)]
    rfl
  | zero => rw [map_zero, map_zero]; rfl
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]; rfl
  | smul a x _ hx => rw [map_smul, map_smul, hx]; rfl

/-- **The string nets in normal form are the drawn ones** with marked points. -/
theorem markedRealise_bijective (hC : IsUnitCentral C) :
    Function.Bijective (markedRealise k Δ hΦ : _root_.StringNet.extendedSpace k C M o base.1 Y →
      MarkedSpace k σ (range Δ.point) (markedArc Δ) (discColour Y)) := by
  obtain ⟨Δ', hp, -, h⟩ := exists_isRecentred Δ cornerPoint_mem
  obtain ⟨χ, hχ, -⟩ := h.exists_germMap (o := o) k hΦ hC hp
  exact ⟨fun x y e => Germ.const_inj.1 (by rw [← hχ x, ← hχ y, e]), markedRealise_surjective Δ hΦ⟩

/-- **A graph with the same normal form at all small heights has its class.** -/
theorem IsRecentred.markedMk_eq (hC : IsUnitCentral C) (h : IsRecentred Δ Δ' cornerPoint)
    (hp : Δ'.point = Δ.point)
    (G : MarkedGraph σ (range Δ.point) (markedArc Δ) (discColour Y))
    {z : _root_.StringNet.extendedSpace k C M o base.1 Y}
    (hz : HasMarkedGerm Δ' (lineClass k base Y) G.1 fun _ => z) :
    markedMk k G = markedRealise k Δ hΦ z := by
  obtain ⟨χ, hχ, hG⟩ := h.exists_germMap (o := o) k hΦ hC hp
  obtain ⟨y, hy⟩ := markedRealise_surjective (o := o) Δ hΦ (markedMk k G)
  rw [← hy, Germ.const_inj.1 ((hχ y).symm.trans ((congrArg χ hy).trans (hG G _ hz)))]

end BordismPresentation.StringNets
