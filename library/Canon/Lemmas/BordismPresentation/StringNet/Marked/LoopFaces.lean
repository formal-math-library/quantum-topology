import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerNormal
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossFace
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossValue
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LegExit

/-!
# Marked polygons with a loop round a vertex

A loop round the vertex `p` cuts off the corners of a marked polygon at `p`.  If the first corner is
one of them, the loop crosses there the edge from the marked point.

## Main results

* `BordismPresentation.StringNets.isFaceValue_discCornerValue`: the first corner is not at `p`.
* `BordismPresentation.StringNets.isFaceValue_discCornerValue_cross`: the first corner is at `p`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped ComplexConjugate
open _root_.StringNet (walk boundaryWord)

universe s v u t

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {C : Type u}

/-- The last side of a face. -/
noncomputable def lastSide (base : {b : F → D // ∀ f, M.face (b f) = f}) (f : F) : D :=
  (⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f) - 1] (base.1 f)

/-- **The legs of a polygon with a loop round `p`**: the arcs in its inner corners and, if the first
corner is at `p`, the two ends of the arc there. -/
theorem exitLegs_cornerExits_eq (o : _root_.StringNet.Orientation M) (X : E → C) (A : C) (p : V)
    {n : ℕ} (col : Fin n → C) (s g e : D → RimExit n) (η : ℝ) (f : F)
    (hs : ∀ d, (col (s d).germ.1, (s d).germ.2) = (A, false))
    (hg : ∀ d, (col (g d).germ.1, (g d).germ.2) = dartLeg o X d)
    (he : ∀ d, (col (e d).germ.1, (e d).germ.2) = (A, true)) :
    exitLegs base col (cornerExits (M := M) p s g e) η f =
      (bif startsAt (M := M) p (base.1 f) then
        [⟨exitPoint base η (base.1 f) (s (base.1 f)), (A, false)⟩] else []) ++
      (arcLegs A (dartLeg o X) (innerCorner (M := M) base.1 p f)
        (fun d => exitPoint base η d (g d)) (fun d => exitPoint base η d (e d))
        (fun d => exitPoint base η ((M.rot⁻¹ * M.flip) d) (s ((M.rot⁻¹ * M.flip) d)))
        (walk M (base.1 f)) ++
      (bif startsAt (M := M) p (base.1 f) then
        [⟨exitPoint base η (lastSide base f) (e (lastSide base f)), (A, true)⟩] else [])) := by
  obtain ⟨m, hm⟩ :=
    Nat.exists_eq_succ_of_ne_zero (_root_.StringNet.walk_period_pos M (base.1 f)).ne'
  have hb : (⇑(M.rot⁻¹ * M.flip))^[m + 1] (base.1 f) = base.1 f := by
    rw [← Nat.succ_eq_add_one, ← hm, Function.iterate_minimalPeriod]
  have hb' := (Function.iterate_succ_apply' _ m (base.1 f)).symm.trans hb
  rw [exitLegs_cornerExits o X A p col s g e η f hs hg he, walk_eq_concat, lastSide, hm,
    Nat.succ_sub_one, arcLegs, List.flatMap_append]
  simp only [cornerLegs, cornerRow, List.flatMap_cons, List.flatMap_nil, List.append_nil, hb',
    innerCorner_last base.1 p hb, cond_false]
  rw [List.flatMap_congr fun i hi => by rw [← innerCorner_of_mem base.1 p hm hi]]

open scoped Manifold

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

/-- After the last side of a face there is no inner corner. -/
theorem innerCorner_lastSide (base : F → D) (p : V) (f : F) :
    innerCorner (M := M) base p f ((⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod
      (⇑(M.rot⁻¹ * M.flip)) (base f) - 1] (base f)) = false := by
  obtain ⟨m, hm⟩ :=
    Nat.exists_eq_succ_of_ne_zero (_root_.StringNet.walk_period_pos M (base f)).ne'
  rw [hm, Nat.succ_sub_one]
  refine innerCorner_last base p ?_
  rw [← Nat.succ_eq_add_one, ← hm, Function.iterate_minimalPeriod]

omit [Finite D] in
/-- Bending does not see the name of the target. -/
theorem bendDisc_heq (y : Center C) {W W' : C} (hW : W = W') {φ : y.1 ⟶ W} {φ' : y.1 ⟶ W'}
    (h : HEq φ φ') : HEq (bendDisc (some y) φ) (bendDisc (some y) φ') := by
  subst hW
  obtain rfl := eq_of_heq h
  rfl

/-- The value in a marked face, read on the line of the legs of its vertex. -/
theorem discCornerValue_heq (o : _root_.StringNet.Orientation M) (base : F → D) (p : V) (A : C)
    (X : E → C) (f : F) (y : Center C) (ψ : y.1 ⟶ boundaryWord M o base X f) {b : Bool}
    (hb : startsAt (M := M) p (base f) = b) {l : List D} (hl : walk M (base f) = l) :
    HEq (discCornerValue o base p A X f (some y) ψ)
      (crossArc A y ((ψ ≫ eqToHom (Autonomous.listObj_eq_of_map_eq (by
          rw [List.map_map, hl]; rfl) : boundaryWord M o base X f =
            lineObj (l.map (dartLeg o X)))) ≫ castLine (List.map_eq_flatMap ..) ≫
        insertArcs A (dartLeg o X) (innerCorner (M := M) base p f) l) b) := by
  subst hb hl
  refine (comp_eqToHom_heq _ _).trans (heq_of_eq ?_)
  simp only [castLine, Category.assoc, eqToHom_trans_assoc]
  rfl

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The colour of a vertex with an edge from a marked point, read on the line of its legs. -/
theorem vertexColour_eq_bendDisc {G : GraphData C S} {v : Fin G.numVertices}
    (o : _root_.StringNet.Orientation M) (base : F → D) (X : E → C) (f : F) (y : Center C)
    {l : List D} (hl : walk M (base f) = l) (he : G.ends v = (y.1, false) :: l.map (dartLeg o X))
    {ψ : y.1 ⟶ boundaryWord M o base X f} (hψ : HEq (G.vertexColour v) (bendDisc (some y) ψ)) :
    G.vertexColour v ≫ castLine he = bendDisc (some y) (ψ ≫ eqToHom
      (Autonomous.listObj_eq_of_map_eq (by rw [List.map_map, hl]; rfl) : boundaryWord M o base X f =
        lineObj (l.map (dartLeg o X)))) :=
  eq_of_heq ((comp_eqToHom_heq _ _).trans (hψ.trans (bendDisc_heq y
    (Autonomous.listObj_eq_of_map_eq (by rw [List.map_map, hl]; rfl))
      (comp_eqToHom_heq _ _).symm)))

/-- **The reading of a marked face** with arcs in its inner corners. -/
theorem isFaceValue_discCornerValue (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (o : _root_.StringNet.Orientation M) (base : F → D) (p : V) (A : C)
    (X : E → C) (f : F) (y : Center C) (hp : startsAt (M := M) p (base f) = false)
    {v : Fin G.numVertices} (hvQ : G.vertex v ∈ h '' unitSquare)
    (hone : ∀ w, G.vertex w ∈ h '' unitSquare → w = v) (a₀ : Fin G.numEdges × Bool)
    (a : D → Fin G.numEdges × Bool) (z : ℂ) (star stop start : D → ℂ)
    (hhe : G.halfEdges v = a₀ :: (walk M (base f)).map a)
    (he : G.ends v = (y.1, false) :: (walk M (base f)).map (dartLeg o X))
    {ψ : y.1 ⟶ boundaryWord M o base X f} (hψ : HEq (G.vertexColour v) (bendDisc (some y) ψ))
    (hleg : ∃ τ ∈ Icc (0 : ℝ) 1, G.germ a₀ τ = h z ∧ G.germ a₀ '' Icc 0 τ ⊆ h '' unitSquare)
    (hstar : ∀ d ∈ walk M (base f), ∃ τ ∈ Icc (0 : ℝ) 1, G.germ (a d) τ = h (star d) ∧
      G.germ (a d) '' Icc 0 τ ⊆ h '' unitSquare)
    (harc : ∀ d ∈ walk M (base f), innerCorner (M := M) base p f d = true →
      ∃ e, ∃ τ₀ ∈ Icc (0 : ℝ) 1, ∃ τ₁ ∈ Icc (0 : ℝ) 1, τ₀ < τ₁ ∧ G.edge e τ₀ = h (start d) ∧
        G.edge e τ₁ = h (stop d) ∧ G.edge e '' Icc τ₀ τ₁ ⊆ h '' unitSquare)
    (H : HasLegs G.toGraphData h unitSquare (⟨z, (y.1, false)⟩ :: arcLegs A (dartLeg o X)
      (innerCorner (M := M) base p f) star stop start (walk M (base f))))
    (hr : IsRimList (⟨z, (y.1, false)⟩ :: arcLegs A (dartLeg o X)
      (innerCorner (M := M) base p f) star stop start (walk M (base f)))) :
    IsFaceValue G.toGraphData h ((y.1, false) :: (walk M (base f)).flatMap
        (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e)))
      (bendDisc (some y) (discCornerValue o base p A X f (some y) ψ)) := by
  have hw := walk_eq_concat (M := M) (base f)
  rw [hw] at hhe he hstar harc H hr
  have hv := hasValue_markedCorner hC G hd isPiece_unitSquare hvQ hone A y (dartLeg o X) _ _ _
    (innerCorner_lastSide base p f) a₀ a z star stop start hhe he
    (vertexColour_eq_bendDisc o base X f y hw he hψ) hleg hstar harc H
  have e := flatMap_innerCorner o base p A X f
  rw [hp, hw] at e
  simp only [optLeg, cond_false, List.nil_append, List.append_nil] at e
  refine ⟨_, hr, congrArg ((y.1, false) :: ·) ((map_colour_arcLegs ..).trans
    (e.trans (congrArg (List.flatMap _) hw.symm))), hasValue_congr hv rfl
      (a := (y.1, false) :: (walk M (base f)).flatMap
        (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e)))
      (bendDisc (some y) (discCornerValue o base p A X f (some y) ψ)) _ ?_⟩
  refine (comp_eqToHom_heq _ _).trans (HEq.symm ?_)
  exact bendDisc_heq y (congrArg lineObj ((congrArg (List.flatMap _) hw).trans e.symm))
    ((discCornerValue_heq o base p A X f y ψ hp hw).trans (comp_eqToHom_heq _ _))

/-- **The reading of a marked face** in which the loop crosses the edge from the marked point. -/
theorem isFaceValue_discCornerValue_cross (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) {q v : Fin G.numVertices} {e l e₀ e' : Fin G.numEdges}
    {q₀ v₀ n : ℂ} {b₁ b₂ : ℝ} (hn : n ≠ 0) (hb : b₁ < b₂)
    (hq : q₀ ∈ unitSquare ∧ (conj n * q₀).re ≤ b₁ ∧ G.vertex q = h q₀)
    (hv : v₀ ∈ unitSquare ∧ b₂ ≤ (conj n * v₀).re ∧ G.vertex v = h v₀)
    (hone : ∀ w, G.vertex w ∈ h '' unitSquare → w = q ∨ w = v)
    (hstrip : ∀ z ∈ unitSquare, (conj n * z).re ∈ Icc b₁ b₂ → h z ∈ G.support →
      z ∈ segment ℝ q₀ v₀)
    (hlead : ∀ z ∈ segment ℝ q₀ v₀, (conj n * z).re ∈ Ioo b₁ b₂ →
      ∃ τ ∈ Icc (0 : ℝ) 1, G.germ (e', false) τ = h z ∧
        G.germ (e', false) '' Icc 0 τ ⊆ h '' segment ℝ z v₀)
    (o : _root_.StringNet.Orientation M) (base : F → D) (p : V) (A : C) (X : E → C) (f : F)
    (y : Center C) (hp : startsAt (M := M) p (base f) = true)
    (hhq : G.halfEdges q = [(e, false), (l, false), (e₀, true), (l, true)])
    (heq : G.ends q = [(y.1, false), (A, false), (y.1, true), (A, true)])
    (hcq : G.vertexColour q ≫ castLine heq = letterCrossing y (A, false))
    (a : D → Fin G.numEdges × Bool) (z₁ z₂ z₃ : ℂ) (star stop start : D → ℂ)
    (hhe : G.halfEdges v = (e', false) :: (walk M (base f)).map a)
    (he : G.ends v = (y.1, false) :: (walk M (base f)).map (dartLeg o X))
    {ψ : y.1 ⟶ boundaryWord M o base X f} (hψ : HEq (G.vertexColour v) (bendDisc (some y) ψ))
    (hlow : ∀ c ∈ [((e, false), z₁), ((l, false), z₂), ((l, true), z₃)], ∃ τ ∈ Icc (0 : ℝ) 1,
      G.germ c.1 τ = h c.2 ∧ G.germ c.1 '' Icc 0 τ ⊆ h '' (unitSquare ∩ lowerSide n b₁))
    (hstar : ∀ d ∈ walk M (base f), ∃ τ ∈ Icc (0 : ℝ) 1, G.germ (a d) τ = h (star d) ∧
      G.germ (a d) '' Icc 0 τ ⊆ h '' (unitSquare ∩ upperSide n b₂))
    (harc : ∀ d ∈ walk M (base f), innerCorner (M := M) base p f d = true →
      ∃ e, ∃ τ₀ ∈ Icc (0 : ℝ) 1, ∃ τ₁ ∈ Icc (0 : ℝ) 1, τ₀ < τ₁ ∧ G.edge e τ₀ = h (start d) ∧
        G.edge e τ₁ = h (stop d) ∧ G.edge e '' Icc τ₀ τ₁ ⊆ h '' (unitSquare ∩ upperSide n b₂))
    (H : HasLegs G.toGraphData h unitSquare (⟨z₁, (y.1, false)⟩ :: ⟨z₂, (A, false)⟩ ::
      (arcLegs A (dartLeg o X) (innerCorner (M := M) base p f) star stop start (walk M (base f)) ++
        [⟨z₃, (A, true)⟩])))
    (hr : IsRimList (⟨z₁, (y.1, false)⟩ :: ⟨z₂, (A, false)⟩ ::
      (arcLegs A (dartLeg o X) (innerCorner (M := M) base p f) star stop start (walk M (base f)) ++
        [⟨z₃, (A, true)⟩]))) :
    IsFaceValue G.toGraphData h ((y.1, false) :: (walk M (base f)).flatMap
        (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e)))
      (bendDisc (some y) (discCornerValue o base p A X f (some y) ψ)) := by
  have hw := walk_eq_concat (M := M) (base f)
  rw [hw] at hhe he hstar harc H hr
  have hval := hasValue_crossedCorner hC G hd hn hb hq hv hone hstrip hlead A y hhq heq hcq
    (dartLeg o X) _ _ _ (innerCorner_lastSide base p f) a z₁ z₂ z₃ star stop start hhe he
    (vertexColour_eq_bendDisc o base X f y hw he hψ) hlow hstar harc H
  have e := flatMap_innerCorner o base p A X f
  rw [hp, hw] at e
  simp only [optLeg, cond_true] at e
  refine ⟨_, hr, congrArg ((y.1, false) :: ·) (Eq.trans ?_
    (e.trans (congrArg (List.flatMap _) hw.symm))), hasValue_congr hval rfl
      (a := (y.1, false) :: (walk M (base f)).flatMap
        (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e)))
      (bendDisc (some y) (discCornerValue o base p A X f (some y) ψ)) _ ?_⟩
  · simp [map_colour_arcLegs]
  refine (comp_eqToHom_heq _ _).trans (HEq.symm ?_)
  exact bendDisc_heq y (congrArg lineObj ((congrArg (List.flatMap _) hw).trans e.symm))
    (discCornerValue_heq o base p A X f y ψ hp hw)

end BordismPresentation.StringNets
