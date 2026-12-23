/-
Components of homotopy fibres of maps of spaces with sums.
-/
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.HigherCat.UnderlyingSegalProduct
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeTransport
import Canon.Lemmas.FusionFieldTheory.FixedPoints.StrictVertex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.UnitCap
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherFusion.GappedBoundary.ScalarAction.RelativeWitness

/-!
# Fibres of restrictions of spaces with sums

Let a map of Kan complexes have a section at a base point and be compatible with sums, given
by a space of pairs over the squares of source and target and a sum of pairs, the summand with a
second part at the unit being unchanged. Then loops of the target act trivially on the components
of the fibre, so two points of the fibre in one component of the source are in one component of
the fibre.

## Main results

* `HigherCat.π₀_mk_pathVertex_edge`: a point moved along an edge.
* `HigherCat.π₀_mk_strictVertex_eq_of_sum`: **the fibre injects on components.**
-/


open CategoryTheory Simplicial Opposite MonoidalCategory HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd)
open SSet.modelCategoryQuillen
open FusionFieldTheory (strictVertex)

noncomputable section

namespace HigherCat

variable {X X' : SSet.{0}} (r : X ⟶ X') {z : X' _⦋0⦌}

/-- The start of the map of an edge at a vertex. -/
theorem pathVertex_start {x : X _⦋0⦌} (γ : SSet.Edge (r.app (op ⦋0⦌) x) z) :
    (SSet.const x : Δ[0] ⟶ X) ≫ r =
      pathSpace.ofHom (SSet.yonedaEquiv.symm γ.edge) ≫ pathSpace.ev X' 0 := by
  rw [pathSpace.ofHom_ev, intervalVertex_zero_comp_edge, SSet.const_comp]

/-- The end of the map of an edge at a vertex. -/
theorem pathVertex_end {x : X _⦋0⦌} (γ : SSet.Edge (r.app (op ⦋0⦌) x) z) :
    𝟙 Δ[0] ≫ (SSet.const z : Δ[0] ⟶ X') =
      pathSpace.ofHom (SSet.yonedaEquiv.symm γ.edge) ≫ pathSpace.ev X' 1 := by
  rw [pathSpace.ofHom_ev, intervalVertex_one_comp_edge, Category.id_comp]

/-- A vertex with an edge from its image, in the homotopy fibre. -/
def pathVertex (x : X _⦋0⦌) (γ : SSet.Edge (r.app (op ⦋0⦌) x) z) :
    (hoPullback r (SSet.const z : Δ[0] ⟶ X')) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk (SSet.const x) (𝟙 _)
    (pathSpace.ofHom (SSet.yonedaEquiv.symm γ.edge)) (pathVertex_start r γ) (pathVertex_end r γ))

/-- The vertex with a degenerate edge is the strict vertex. -/
theorem pathVertex_eq_strictVertex {x : X _⦋0⦌} (hx : r.app (op ⦋0⦌) x = z)
    (γ : SSet.Edge (r.app (op ⦋0⦌) x) z) (hγ : γ.edge = X'.σ 0 z) :
    pathVertex r x γ = strictVertex r x hx := by
  refine congrArg SSet.yonedaEquiv ((hoPullback.mk_congr _ _ rfl rfl ?_).trans
    (hoPullback.lift_eq_mk _).symm)
  rw [hγ, ← Category.assoc, SSet.const_comp, hx, pathSpace.ofHom, pathSpace.const,
    ← MonoidalClosed.curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd,
    FusionFieldTheory.yonedaEquiv_symm_σ, SSet.comp_const, SSet.comp_const]

/-- Vertices with equal data. -/
theorem pathVertex_congr {x x' : X _⦋0⦌} (h : x = x') (γ : SSet.Edge (r.app (op ⦋0⦌) x) z)
    (γ' : SSet.Edge (r.app (op ⦋0⦌) x') z) (hγ : γ.edge = γ'.edge) :
    pathVertex r x γ = pathVertex r x' γ' := by
  subst h
  exact congrArg SSet.yonedaEquiv (hoPullback.mk_congr _ _ rfl rfl (by rw [hγ]))

/-- Strict vertices at equal points are equal. -/
theorem strictVertex_congr_point {x x' : X _⦋0⦌} (h : x = x') (hx : r.app (op ⦋0⦌) x = z)
    (hx' : r.app (op ⦋0⦌) x' = z) : strictVertex r x hx = strictVertex r x' hx' := by
  subst h
  rfl

/-- Maps of fibres carry vertices with edges to such vertices. -/
theorem map_pathVertex {Y Y' : SSet.{0}} {r' : Y ⟶ Y'} (a : X ⟶ Y) (c : X' ⟶ Y')
    (w : r ≫ c = a ≫ r') {w₀ : Y' _⦋0⦌}
    (w' : (SSet.const z : Δ[0] ⟶ X') ≫ c = 𝟙 _ ≫ SSet.const w₀) (x : X _⦋0⦌)
    (γ : SSet.Edge (r.app (op ⦋0⦌) x) z)
    (γ' : SSet.Edge (r'.app (op ⦋0⦌) (a.app (op ⦋0⦌) x)) w₀)
    (hγ : c.app (op ⦋1⦌) γ.edge = γ'.edge) :
    (hoPullback.map (g := SSet.const z) (g' := SSet.const w₀) a (𝟙 _) c w w').app (op ⦋0⦌)
        (pathVertex r x γ) = pathVertex r' (a.app (op ⦋0⦌) x) γ' := by
  rw [pathVertex, pathVertex, ← SSet.yonedaEquiv_comp, hoPullback.mk_map]
  refine congrArg SSet.yonedaEquiv (hoPullback.mk_congr _ _ (SSet.const_comp _ _)
    (Category.comp_id _) ?_)
  rw [pathSpace.ofHom, ← MonoidalClosed.curry_natural_right, Category.assoc,
    SSet.yonedaEquiv_symm_comp, hγ]
  rfl

/-- **A vertex moved along an edge**: with the image of an edge it is the end of the edge. -/
theorem π₀_mk_pathVertex_edge {x y : X _⦋0⦌} (hy : r.app (op ⦋0⦌) y = z) (e : SSet.Edge x y)
    (γ : SSet.Edge (r.app (op ⦋0⦌) x) z) (hγ : γ.edge = r.app (op ⦋1⦌) e.edge) :
    SSet.π₀.mk (pathVertex r x γ) = SSet.π₀.mk (strictVertex r y hy) := by
  let E : Δ[1] ⟶ X := SSet.yonedaEquiv.symm e.edge
  let t : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let P : (Δ[1] : SSet.{0}) ⟶ pathSpace X' := MonoidalClosed.curry (intervalMax ≫ E ≫ r)
  have hE₀ : intervalVertex 0 ≫ E = SSet.const x := intervalVertex_zero_comp_edge e
  have hE₁ : intervalVertex 1 ≫ E = SSet.const y := intervalVertex_one_comp_edge e
  have c₀ : E ≫ r = P ≫ pathSpace.ev X' 0 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_zero_id_intervalMax]
  have c₁ : t ≫ (SSet.const z : Δ[0] ⟶ X') = P ≫ pathSpace.ev X' 1 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_one_id_intervalMax, SSet.comp_const]
    rw [← SSet.comp_const t (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌),
      Category.assoc, ← Category.assoc (SSet.const _) E r]
    erw [hE₁]
    rw [SSet.const_comp, hy, SSet.comp_const]
  let H : Δ[1] ⟶ hoPullback r (SSet.const z : Δ[0] ⟶ X') := hoPullback.mk E t P c₀ c₁
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv H) ?_ ?_)
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const, pathVertex]
    refine congrArg SSet.yonedaEquiv ((hoPullback.comp_mk _ _ _ _ _ _).trans
      (hoPullback.mk_congr _ _ hE₀ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_))
    rw [← MonoidalClosed.curry_natural_left, pathSpace.ofHom, hγ,
      ← SSet.yonedaEquiv_symm_comp, whiskerLeft_intervalVertex, Category.assoc,
      reassoc_of% lift_id_const_zero_intervalMax]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const, strictVertex,
      hoPullback.lift_eq_mk]
    refine congrArg SSet.yonedaEquiv ((hoPullback.comp_mk _ _ _ _ _ _).trans
      (hoPullback.mk_congr _ _ hE₁ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_))
    have hEy : E.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = y := by
      have := congrArg SSet.yonedaEquiv hE₁
      rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
    rw [← MonoidalClosed.curry_natural_left, whiskerLeft_intervalVertex, Category.assoc,
      reassoc_of% lift_id_const_one_intervalMax, ← Category.assoc, SSet.comp_const,
      SSet.const_comp, NatTrans.comp_app_apply, hEy, ← Category.assoc, SSet.const_comp,
      pathSpace.const, ← MonoidalClosed.curry_natural_left,
      CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const]

/-- An edge over a degenerate one moves a vertex with an edge from its image. -/
theorem π₀_mk_pathVertex_of_still {x y : X _⦋0⦌} {z' : X' _⦋0⦌} (hx : r.app (op ⦋0⦌) x = z')
    (e : SSet.Edge x y) (he : r.app (op ⦋1⦌) e.edge = X'.σ 0 z')
    (γ : SSet.Edge (r.app (op ⦋0⦌) x) z) (γ' : SSet.Edge (r.app (op ⦋0⦌) y) z)
    (hγ : γ.edge = γ'.edge) :
    SSet.π₀.mk (pathVertex r x γ) = SSet.π₀.mk (pathVertex r y γ') := by
  let E : Δ[1] ⟶ X := SSet.yonedaEquiv.symm e.edge
  let t : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let g := pathSpace.ofHom (SSet.yonedaEquiv.symm γ.edge)
  have hE : E ≫ r = t ≫ (SSet.const x ≫ r) := by
    rw [SSet.yonedaEquiv_symm_comp, he, FusionFieldTheory.yonedaEquiv_symm_σ, SSet.const_comp, hx,
      SSet.comp_const]
  let H : Δ[1] ⟶ hoPullback r (SSet.const z : Δ[0] ⟶ X') :=
    hoPullback.mk E t (t ≫ g) (by rw [Category.assoc, hE, pathVertex_start r γ])
      (by rw [Category.assoc, ← pathVertex_end r γ, Category.id_comp])
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv H) ?_ ?_)
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const, pathVertex]
    refine congrArg SSet.yonedaEquiv ((hoPullback.comp_mk _ _ _ _ _ _).trans
      (hoPullback.mk_congr _ _ (intervalVertex_zero_comp_edge e)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_))
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ t) (𝟙 _), Category.id_comp]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const, pathVertex]
    refine congrArg SSet.yonedaEquiv ((hoPullback.comp_mk _ _ _ _ _ _).trans
      (hoPullback.mk_congr _ _ (intervalVertex_one_comp_edge e)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_))
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ t) (𝟙 _), Category.id_comp]
    exact congrArg (fun e ↦ pathSpace.ofHom (SSet.yonedaEquiv.symm e)) hγ

/-- Vertices of the fibre of a pairing with the same components of both parts are in one
component. -/
theorem π₀_mk_eq_of_pair {X₂ X₂' : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex X']
    [SSet.KanComplex X₂] [SSet.KanComplex X₂'] {r₂ : X₂ ⟶ X₂'} {p q : X₂ ⟶ X} {p' q' : X₂' ⟶ X'}
    (hp : r₂ ≫ p' = p ≫ r) (hq : r₂ ≫ q' = q ≫ r) (hpq : IsWeakEquivalence (lift p q))
    (hpq' : IsWeakEquivalence (lift p' q')) {ζ : X₂' _⦋0⦌}
    (hw₀ : (SSet.const ζ : Δ[0] ⟶ X₂') ≫ p' = 𝟙 _ ≫ SSet.const z)
    (hw₁ : (SSet.const ζ : Δ[0] ⟶ X₂') ≫ q' = 𝟙 _ ≫ SSet.const z)
    {a b : (hoPullback r₂ (SSet.const ζ : Δ[0] ⟶ X₂')) _⦋0⦌}
    (ha : SSet.π₀.mk ((hoPullback.map (g' := SSet.const z) p (𝟙 _) p' hp hw₀).app (op ⦋0⦌) a) =
      SSet.π₀.mk ((hoPullback.map (g' := SSet.const z) p (𝟙 _) p' hp hw₀).app (op ⦋0⦌) b))
    (hb : SSet.π₀.mk ((hoPullback.map (g' := SSet.const z) q (𝟙 _) q' hq hw₁).app (op ⦋0⦌) a) =
      SSet.π₀.mk ((hoPullback.map (g' := SSet.const z) q (𝟙 _) q' hq hw₁).app (op ⦋0⦌) b)) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  have := kanComplex_stdSimplex_zero.{0}
  have := kanComplex_tensor X X
  have := kanComplex_tensor X' X'
  let m := hoPullback.map (f := r₂) (g := (SSet.const ζ : Δ[0] ⟶ X₂')) (f' := r ⊗ₘ r)
    (g' := lift (SSet.const z : Δ[0] ⟶ X') (SSet.const z)) (lift p q) (𝟙 _) (lift p' q')
    (by rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_map, hp, hq])
    (by rw [CartesianMonoidalCategory.comp_lift, hw₀, hw₁, Category.id_comp, Category.id_comp])
  let f₀ := hoPullback.map (f := r ⊗ₘ r) (g := lift (SSet.const z : Δ[0] ⟶ X') (SSet.const z))
    (f' := r) (g' := (SSet.const z : Δ[0] ⟶ X')) (fst X X) (𝟙 _) (fst X' X') (by simp) (by simp)
  let f₁ := hoPullback.map (f := r ⊗ₘ r) (g := lift (SSet.const z : Δ[0] ⟶ X') (SSet.const z))
    (f' := r) (g' := (SSet.const z : Δ[0] ⟶ X')) (snd X X) (𝟙 _) (snd X' X') (by simp) (by simp)
  have hm : IsWeakEquivalence m := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hpq
    (isWeakEquivalence_id _) hpq' _ _
  have hδ : IsIso (lift (𝟙 (Δ[0] : SSet.{0})) (𝟙 _)) := ⟨⟨fst _ _, by simp,
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
  have hi : IsIso (lift f₀ f₁) := isIso_lift_hoPullback_map _ _ _ _ _ _ _ _ _ _
    ⟨⟨𝟙 _, by simp, by simp⟩⟩ hδ ⟨⟨𝟙 _, by simp, by simp⟩⟩
  refine (hm.comp (isWeakEquivalence_of_isIso (lift f₀ f₁))).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  have e₀ : m ≫ f₀ = hoPullback.map p (𝟙 _) p' hp hw₀ := by
    rw [hoPullback.map_comp]
    exact hoPullback.map_congr _ _ (by simp) (by simp) (by simp)
  have e₁ : m ≫ f₁ = hoPullback.map q (𝟙 _) q' hq hw₁ := by
    rw [hoPullback.map_comp]
    exact hoPullback.map_congr _ _ (by simp) (by simp) (by simp)
  refine π₀_mk_prod_eq ?_ ?_
  · rw [← e₀] at ha; exact ha
  · rw [← e₁] at hb; exact hb

/-- Homotopy fibre products of contractible spaces have one component. -/
theorem π₀_mk_eq_of_contractible {A B C : SSet.{0}} [SSet.KanComplex A] [SSet.KanComplex B]
    [SSet.KanComplex C] (hA : IsWeakEquivalence (CartesianMonoidalCategory.toUnit A))
    (hB : IsWeakEquivalence (CartesianMonoidalCategory.toUnit B))
    (hC : IsWeakEquivalence (CartesianMonoidalCategory.toUnit C)) {f : A ⟶ C} {g : B ⟶ C}
    (a b : (hoPullback f g) _⦋0⦌) : SSet.π₀.mk a = SSet.π₀.mk b := by
  refine (HigherFusion.isWeakEquivalence_toUnit_hoPullback hA hB hC f g).bijective_mapπ₀.1 ?_
  refine congrArg SSet.π₀.mk ?_
  rfl

/-- A loop coming from a contractible space does not move a point of the fibre. -/
theorem π₀_mk_pathVertex_of_loop [SSet.KanComplex X'] {X₀' : SSet.{0}} [SSet.KanComplex X₀']
    (h₀' : IsWeakEquivalence (CartesianMonoidalCategory.toUnit X₀')) (u' : X₀' ⟶ X')
    {z₀ : X₀' _⦋0⦌} (hz : u'.app (op ⦋0⦌) z₀ = z) {x : X _⦋0⦌} (hx : r.app (op ⦋0⦌) x = z)
    (η₀ : SSet.Edge z₀ z₀) (η : SSet.Edge (r.app (op ⦋0⦌) x) z)
    (hη : u'.app (op ⦋1⦌) η₀.edge = η.edge) :
    SSet.π₀.mk (pathVertex r x η) = SSet.π₀.mk (strictVertex r x hx) := by
  have := kanComplex_stdSimplex_zero.{0}
  let T : SSet.{0} := Δ[0]
  let pt : T _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hu₀ : (SSet.const z₀ : Δ[0] ⟶ X₀') ≫ u' = 𝟙 _ ≫ SSet.const z := by
    rw [SSet.const_comp, Category.id_comp, hz]
  have hc : (SSet.const z₀ : T ⟶ X₀') ≫ u' = SSet.const x ≫ r := by
    rw [SSet.const_comp, SSet.const_comp, hz, hx]
  have hpt : (SSet.const z₀ : T ⟶ X₀').app (op ⦋0⦌) pt = z₀ := const_app_vertex _ _
  have hc' : (SSet.const x : T ⟶ X).app (op ⦋0⦌) pt = x := const_app_vertex _ _
  have hL := congrArg (SSet.mapπ₀ (hoPullback.map (g := (SSet.const z₀ : Δ[0] ⟶ X₀'))
      (g' := SSet.const z) (SSet.const x : T ⟶ X) (𝟙 _) u' hc hu₀))
    (π₀_mk_eq_of_contractible isWeakEquivalence_toUnit_stdSimplex_zero
      isWeakEquivalence_toUnit_stdSimplex_zero h₀'
      (pathVertex (SSet.const z₀ : T ⟶ X₀') pt (η₀.ofEq hpt.symm rfl))
      (strictVertex (SSet.const z₀ : T ⟶ X₀') pt hpt))
  have e : r.app (op ⦋0⦌) x = r.app (op ⦋0⦌) ((SSet.const x : T ⟶ X).app (op ⦋0⦌) pt) := by
    rw [hc']
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk,
    map_pathVertex (r' := r) _ _ u' hc hu₀ pt _ (η.ofEq e rfl) hη,
    FusionFieldTheory.map_strictVertex _ u' hc hu₀ pt hpt (e.symm.trans hx),
    pathVertex_congr r hc' (η.ofEq e rfl) η rfl,
    strictVertex_congr_point r hc' (e.symm.trans hx) hx] at hL
  exact hL

/-- A loop with a lift at a point does not move a point joined to it over a degenerate edge. -/
theorem π₀_mk_pathVertex_of_lift {x v : X _⦋0⦌} (hx : r.app (op ⦋0⦌) x = z)
    (hv : r.app (op ⦋0⦌) v = z) (e : SSet.Edge x v) (he : r.app (op ⦋1⦌) e.edge = X'.σ 0 z)
    (l : SSet.Edge v v) (γ : SSet.Edge (r.app (op ⦋0⦌) x) z)
    (hγ : γ.edge = r.app (op ⦋1⦌) l.edge) :
    SSet.π₀.mk (pathVertex r x γ) = SSet.π₀.mk (strictVertex r x hx) := by
  let γv : SSet.Edge (r.app (op ⦋0⦌) v) z := γ.ofEq (hx.trans hv.symm) rfl
  let one : ∀ {w : X _⦋0⦌}, r.app (op ⦋0⦌) w = z → SSet.Edge (r.app (op ⦋0⦌) w) z :=
    fun hw ↦ (SSet.Edge.id z).ofEq hw.symm rfl
  refine (π₀_mk_pathVertex_of_still r hx e he γ γv rfl).trans
    ((π₀_mk_pathVertex_edge r hv l γv hγ).trans ?_)
  rw [← pathVertex_eq_strictVertex r hv (one hv) rfl,
    ← π₀_mk_pathVertex_of_still r hx e he (one hx) (one hv) rfl,
    pathVertex_eq_strictVertex r hx (one hx) rfl]

/-- Images of vertices with edges, in one component with the strict ones. -/
theorem π₀_mk_map_pathVertex {X₂ X₂' : SSet.{0}} {r₂ : X₂ ⟶ X₂'} {p : X₂ ⟶ X} {p' : X₂' ⟶ X'}
    (hp : r₂ ≫ p' = p ≫ r) {ζ : X₂' _⦋0⦌}
    (hw : (SSet.const ζ : Δ[0] ⟶ X₂') ≫ p' = 𝟙 _ ≫ SSet.const z) {a : X₂ _⦋0⦌}
    (ha : r₂.app (op ⦋0⦌) a = ζ) (δ : SSet.Edge (r₂.app (op ⦋0⦌) a) ζ) {x : X _⦋0⦌}
    (hax : p.app (op ⦋0⦌) a = x) (hx : r.app (op ⦋0⦌) x = z)
    (γ : SSet.Edge (r.app (op ⦋0⦌) x) z) (hγ : p'.app (op ⦋1⦌) δ.edge = γ.edge) :
    (hoPullback.map (g' := SSet.const z) p (𝟙 _) p' hp hw).app (op ⦋0⦌) (pathVertex r₂ a δ) =
        pathVertex r x γ ∧
      (hoPullback.map (g' := SSet.const z) p (𝟙 _) p' hp hw).app (op ⦋0⦌) (strictVertex r₂ a ha) =
        strictVertex r x hx := by
  subst hax
  exact ⟨map_pathVertex r₂ p p' hp hw a δ γ hγ,
    FusionFieldTheory.map_strictVertex p p' hp hw a ha hx⟩

section Sum

variable [SSet.KanComplex X'] {X₀ X₀' X₂ X₂' : SSet.{0}} [SSet.KanComplex X₀]
  [SSet.KanComplex X₀'] [SSet.KanComplex X₂] [SSet.KanComplex X₂'] [SSet.KanComplex X]
  {r₀ : X₀ ⟶ X₀'} [Fibration r₀] {r₂ : X₂ ⟶ X₂'} {u : X₀ ⟶ X} {u' : X₀' ⟶ X'}
  {t : X ⟶ X₀} {t' : X' ⟶ X₀'} (hu : r₀ ≫ u' = u ≫ r) (ht : r ≫ t' = t ≫ r₀)
  {p q σ : X₂ ⟶ X} {p' q' σ' : X₂' ⟶ X'} (hp : r₂ ≫ p' = p ≫ r) (hq : r₂ ≫ q' = q ≫ r)
  (hσ : r₂ ≫ σ' = σ ≫ r) (hpq : IsWeakEquivalence (lift p q))
  (hpq' : IsWeakEquivalence (lift p' q')) {i : X ⟶ X₂} {i' j' : X' ⟶ X₂'}
  (hi : r ≫ i' = i ≫ r₂) (hij : u' ≫ i' = u' ≫ j') (hip : i ≫ p = 𝟙 X)
  (hiq : i ≫ q = t ≫ u) (hiq' : i' ≫ q' = t' ≫ u') (hjp' : j' ≫ p' = t' ≫ u')
  (hjq' : j' ≫ q' = 𝟙 X') (his : i ≫ σ = 𝟙 X) (hjs : j' ≫ σ' = 𝟙 X')
  (hip' : i' ≫ p' = 𝟙 X') (his' : i' ≫ σ' = 𝟙 X') (htu' : u' ≫ t' = 𝟙 X₀')
  (h₀ : IsWeakEquivalence (CartesianMonoidalCategory.toUnit X₀))
  (h₀' : IsWeakEquivalence (CartesianMonoidalCategory.toUnit X₀')) {s : X' ⟶ X} (hs : s ≫ r = 𝟙 X')
  {e₀ : X₀ _⦋0⦌}

include hu ht hp hq hσ hpq hpq' hi hij hip hiq hiq' hjp' hjq' his hjs hip' his' htu' h₀ h₀' hs
/-- **The fibre injects on components.** -/
theorem π₀_mk_strictVertex_eq_of_sum {z₀ : X₀' _⦋0⦌} (he₀ : r₀.app (op ⦋0⦌) e₀ = z₀)
    (hz : u'.app (op ⦋0⦌) z₀ = z) (hsz : s.app (op ⦋0⦌) z = u.app (op ⦋0⦌) e₀) {x y : X _⦋0⦌}
    (hx : r.app (op ⦋0⦌) x = z) (hy : r.app (op ⦋0⦌) y = z)
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    SSet.π₀.mk (strictVertex r x hx) = SSet.π₀.mk (strictVertex r y hy) := by
  have := kanComplex_stdSimplex_zero.{0}
  have := kanComplex_tensor X X
  have := kanComplex_tensor X' X'
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  let γ : SSet.Edge z z := (e.map r).ofEq hx hy
  let γx : ∀ {w : X _⦋0⦌}, r.app (op ⦋0⦌) w = z → SSet.Edge (r.app (op ⦋0⦌) w) z :=
    fun hw ↦ γ.ofEq hw.symm rfl
  -- the loop acts trivially at `x`
  suffices key : SSet.π₀.mk (pathVertex r x (γx hx)) = SSet.π₀.mk (strictVertex r x hx) from
    key.symm.trans (π₀_mk_pathVertex_edge r hy e (γx hx) rfl)
  clear_value γ
  have hu₀ : ∀ {b : X₀ _⦋0⦌}, r₀.app (op ⦋0⦌) b = z₀ →
      r.app (op ⦋0⦌) (u.app (op ⦋0⦌) b) = z := fun {b} hb ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app hu.symm (op ⦋0⦌)) b).trans
      ((congrArg (u'.app (op ⦋0⦌)) hb).trans hz)
  have htz : t'.app (op ⦋0⦌) z = z₀ := by
    rw [← hz, ← NatTrans.comp_app_apply, htu']
    rfl
  let a := i.app (op ⦋0⦌) x
  let ζ := i'.app (op ⦋0⦌) z
  have ha : r₂.app (op ⦋0⦌) a = ζ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hi.symm (op ⦋0⦌)) x).trans
      (congrArg (i'.app (op ⦋0⦌)) hx)
  have hζ : j'.app (op ⦋0⦌) z = ζ := by
    simp only [ζ, ← hz, ← NatTrans.comp_app_apply, hij]
  let δ : SSet.Edge (r₂.app (op ⦋0⦌) a) ζ := (γ.map j').ofEq (hζ.trans ha.symm) hζ
  have hb : r₀.app (op ⦋0⦌) (t.app (op ⦋0⦌) x) = z₀ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app ht.symm (op ⦋0⦌)) x).trans
      ((congrArg (t'.app (op ⦋0⦌)) hx).trans htz)
  obtain ⟨ε, hε⟩ := FusionFieldTheory.Colour.exists_edge_over_of_strictVertex r₀ hb he₀
    (π₀_mk_eq_of_contractible (f := r₀) (g := (SSet.const z₀ : Δ[0] ⟶ X₀')) h₀
      isWeakEquivalence_toUnit_stdSimplex_zero h₀' _ _)
  have hw : ∀ {p' : X₂' ⟶ X'}, p'.app (op ⦋0⦌) ζ = z →
      (SSet.const ζ : Δ[0] ⟶ X₂') ≫ p' = 𝟙 _ ≫ SSet.const z := fun h ↦ by
    rw [SSet.const_comp, Category.id_comp, h]
  have hw₀ : p'.app (op ⦋0⦌) ζ = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hip' (op ⦋0⦌)) z
  have hw₁ : q'.app (op ⦋0⦌) ζ = z :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hiq' (op ⦋0⦌)) z).trans
      ((congrArg (u'.app (op ⦋0⦌)) htz).trans hz)
  have hw₂ : σ'.app (op ⦋0⦌) ζ = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app his' (op ⦋0⦌)) z
  have hap : p.app (op ⦋0⦌) a = x := ConcreteCategory.congr_hom (NatTrans.congr_app hip (op ⦋0⦌)) x
  have haq : q.app (op ⦋0⦌) a = u.app (op ⦋0⦌) (t.app (op ⦋0⦌) x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hiq (op ⦋0⦌)) x
  have has : σ.app (op ⦋0⦌) a = x := ConcreteCategory.congr_hom (NatTrans.congr_app his (op ⦋0⦌)) x
  have htu : (t' ≫ u').app (op ⦋0⦌) z = z := (congrArg (u'.app (op ⦋0⦌)) htz).trans hz
  let η : SSet.Edge (r.app (op ⦋0⦌) x) z := (γ.map (t' ≫ u')).ofEq (htu.trans hx.symm) htu
  obtain ⟨ep, ep'⟩ := π₀_mk_map_pathVertex r hp (hw hw₀) ha δ hap hx η
    (ConcreteCategory.congr_hom (NatTrans.congr_app hjp' (op ⦋1⦌)) γ.edge)
  obtain ⟨eq₁, eq₁'⟩ := π₀_mk_map_pathVertex r hq (hw hw₁) ha δ haq (hu₀ hb) (γx (hu₀ hb))
    (ConcreteCategory.congr_hom (NatTrans.congr_app hjq' (op ⦋1⦌)) γ.edge)
  obtain ⟨es, es'⟩ := π₀_mk_map_pathVertex r hσ (hw hw₂) ha δ has hx (γx hx)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hjs (op ⦋1⦌)) γ.edge)
  have hpairs : SSet.π₀.mk (pathVertex r₂ a δ) = SSet.π₀.mk (strictVertex r₂ a ha) := by
    refine π₀_mk_eq_of_pair r hp hq hpq hpq' (hw hw₀) (hw hw₁) ?_ ?_
    · rw [ep, ep']
      exact π₀_mk_pathVertex_of_loop r h₀' u' hz hx ((γ.map t').ofEq htz htz) η rfl
    · rw [eq₁, eq₁']
      refine π₀_mk_pathVertex_of_lift r (hu₀ hb) (hu₀ he₀) (ε.map u) ?_
        ((γ.map s).ofEq hsz hsz) (γx (hu₀ hb))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hs.symm (op ⦋1⦌)) γ.edge)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hu.symm (op ⦋1⦌)) ε.edge).trans ?_
      rw [NatTrans.comp_app_apply, hε, SSet.σ_naturality_apply, hz]
  rw [← es, ← es', ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hpairs]

end Sum

end HigherCat
