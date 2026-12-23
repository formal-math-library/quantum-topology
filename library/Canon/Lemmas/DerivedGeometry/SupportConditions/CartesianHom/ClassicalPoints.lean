/-
Points of a corepresented left fibration over the image of a right adjoint from a category.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.SSet.ArrowTriangle

/-!
# Classical points of a corepresented left fibration

Let `q : P ⟶ A` be a left fibration with a strongly initial vertex `c` and `G` a right adjoint
from the nerve of a category.  The transposes of the images of the edges from `c` identify the
components of the fibre over `G b` with the maps to `b`, and parallel vertical edges in such a
fibre are homotopic.

## Main results

* `InfinityCat.Adjunction.exists_pointHom_eq`: every map is the map of a point.
* `InfinityCat.Adjunction.exists_edge_of_pointHom_eq`: points with one map are connected.
* `InfinityCat.Adjunction.nonempty_compStruct_of_vertical`: parallel vertical edges are homotopic.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowVertex (pullbackSimplex fst_pullbackSimplex snd_pullbackSimplex)

noncomputable section

namespace InfinityCat

/-- Simplices of a fibre product with the same components are equal. -/
theorem pullbackSimplex_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {n : ℕ}
    {s t : (pullback f g : SSet.{u}) _⦋n⦌}
    (h₁ : (pullback.fst f g).app _ s = (pullback.fst f g).app _ t)
    (h₂ : (pullback.snd f g).app _ s = (pullback.snd f g).app _ t) : s = t := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂]

/-- The two components of a simplex of a fibre product have one image. -/
theorem app_fst_pullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) {n : SimplexCategoryᵒᵖ}
    (s : (pullback f g : SSet.{u}).obj n) :
    f.app n ((pullback.fst f g).app n s) = g.app n ((pullback.snd f g).app n s) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := f) (g := g)) n) s

variable {C : Type (u + 1)} [Category.{u} C] {A : SSet.{u + 1}} {hA : SSet.Quasicategory A}
  {hN : SSet.Quasicategory (nerve C : SSet.{u + 1})}
  {F : A ⟶ nerve C} {G : (nerve C : SSet.{u + 1}) ⟶ A}

namespace NerveEdge

/-- The object of a vertex of a nerve. -/
def obj (x : (nerve C : SSet.{u + 1}) _⦋0⦌) : C :=
  nerveEquiv x

/-- The map of an edge of a nerve. -/
def hom {x y : (nerve C : SSet.{u + 1}) _⦋0⦌} (e : Edge x y) : obj x ⟶ obj y :=
  nerve.homEquiv e

/-- The edge of a map between the objects of two vertices. -/
def mk {x y : (nerve C : SSet.{u + 1}) _⦋0⦌} (f : obj x ⟶ obj y) : Edge x y :=
  nerve.homEquiv.symm f

theorem hom_mk {x y : (nerve C : SSet.{u + 1}) _⦋0⦌} (f : obj x ⟶ obj y) : hom (mk f) = f :=
  Equiv.apply_symm_apply _ _

theorem hom_injective {x y : (nerve C : SSet.{u + 1}) _⦋0⦌} :
    Function.Injective (hom : Edge x y → _) :=
  nerve.homEquiv.injective

theorem hom_comp {x y z : (nerve C : SSet.{u + 1}) _⦋0⦌} {a : Edge x y} {b : Edge y z}
    {c : Edge x z} (t : Edge.CompStruct a b c) : hom a ≫ hom b = hom c :=
  nerve.homEquiv_comp t

theorem hom_id (x : (nerve C : SSet.{u + 1}) _⦋0⦌) : hom (Edge.id x) = 𝟙 (obj x) :=
  nerve.homEquiv_id x

/-- Edges with one simplex have one map, up to the equalities of their ends. -/
theorem hom_congr {x y x' y' : (nerve C : SSet.{u + 1}) _⦋0⦌} (a : Edge x y) (b : Edge x' y')
    (hx : x = x') (hy : y = y') (h : a.edge = b.edge) :
    hom a = eqToHom (congrArg obj hx) ≫ hom b ≫ eqToHom (congrArg obj hy.symm) := by
  subst hx hy
  rw [Edge.ext h, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A degenerate edge has the transport as its map. -/
theorem hom_eq_eqToHom {x y : (nerve C : SSet.{u + 1}) _⦋0⦌} (a : Edge x y) (h : x = y)
    (ha : a.edge = (nerve C : SSet.{u + 1}).σ 0 x) : hom a = eqToHom (congrArg NerveEdge.obj h) := by
  subst h
  rw [eqToHom_refl, ← hom_id]
  exact congrArg hom (Edge.ext ha)

end NerveEdge

open NerveEdge

namespace Adjunction

variable (adj : Adjunction (C := ⟨A, hA⟩) (D := ⟨nerve C, hN⟩) (InducedCategory.homMk F)
  (InducedCategory.homMk G)) {P : SSet.{u + 1}} (q : P ⟶ A)

/-- The counit at a vertex, as a map of the category. -/
def counitHom (b : (nerve C) _⦋0⦌) :
    obj (F.app _ (G.app _ b)) ⟶ obj b :=
  hom (InfinityCat.componentEdge (X := (nerve C : SSet.{u + 1})) (Y := nerve C)
    adj.counit adj.ι₀_counit adj.ι₁_counit b)

/-- The map of the category carried by an edge whose end lies over the image of `b`. -/
def pointHom {x y : P _⦋0⦌} (a : Edge x y) {b : (nerve C) _⦋0⦌}
    (hy : q.app _ y = G.app _ b) :
    obj (F.app _ (q.app _ x)) ⟶ obj b :=
  hom (((a.map q).map F).ofEq rfl (congrArg (F.app _) hy)) ≫ adj.counitHom b

/-- A composite carries the composite of the maps. -/
theorem pointHom_comp {x y z : P _⦋0⦌} {a : Edge x y} {w : Edge y z} {e : Edge x z}
    (t : Edge.CompStruct a w e) {b : (nerve C) _⦋0⦌} (hz : q.app _ z = G.app _ b) :
    adj.pointHom q e hz =
      hom ((a.map q).map F) ≫ adj.pointHom q w hz := by
  rw [pointHom, pointHom, ← Category.assoc]
  have T : Edge.CompStruct ((a.map q).map F)
      (((w.map q).map F).ofEq rfl (congrArg (F.app _) hz))
      (((e.map q).map F).ofEq rfl (congrArg (F.app _) hz)) :=
    ((t.map q).map F).ofEq rfl rfl rfl
  exact congrArg (· ≫ adj.counitHom b) (hom_comp T).symm

/-- A map over the base keeps the carried maps. -/
theorem pointHom_map {P' : SSet.{u + 1}} (q' : P' ⟶ A) (r : P ⟶ P')
    {x y : P _⦋0⦌} (a : Edge x y) {b : (nerve C) _⦋0⦌} (hy : (r ≫ q').app _ y = G.app _ b) :
    adj.pointHom q' (a.map r) hy = adj.pointHom (r ≫ q') a hy :=
  rfl

/-- Edges from a strongly initial vertex to one vertex carry one map. -/
theorem pointHom_eq_of_isStronglyInitial {x y : P _⦋0⦌} (hx : IsStronglyInitial x)
    (a a' : Edge x y) {b : (nerve C) _⦋0⦌} (hy : q.app _ y = G.app _ b) :
    adj.pointHom q a hy = adj.pointHom q a' hy :=
  congrArg (fun e => hom e ≫ adj.counitHom b)
    (Edge.ext (SSet.map_edge_eq_of_isStronglyInitial (B := nerve C) (q ≫ F) hx a a'))

/-- Points joined by a vertical edge have the same map. -/
theorem pointHom_eq_of_vertical {x y y' : P _⦋0⦌} (hx : IsStronglyInitial x) (a : Edge x y)
    (a' : Edge x y') (w : Edge y y') {b : (nerve C) _⦋0⦌} (hy : q.app _ y = G.app _ b)
    (hy' : q.app _ y' = G.app _ b) (hw : q.app _ w.edge = A.σ 0 (G.app _ b)) :
    adj.pointHom q a hy = adj.pointHom q a' hy' := by
  obtain ⟨t⟩ := hx.nonempty_compStruct a w a'
  refine congrArg (· ≫ adj.counitHom b) ?_
  let f := ((a.map q).map F).ofEq rfl (congrArg (F.app _) hy)
  let g := (a'.map (q ≫ F)).ofEq rfl (congrArg (F.app _) hy')
  have T : Edge.CompStruct f (Edge.id _) g := ((t.map q).map F).ofEq rfl (by
    rw [Edge.map_edge, Edge.map_edge, Edge.id_edge, hw, σ_naturality_apply]) rfl
  have h := hom_comp T
  rw [NerveEdge.hom_id, Category.comp_id] at h
  exact h

/-- The base change of a corepresented left fibration along the right adjoint has a strongly
initial vertex, reached from the initial vertex by an edge that carries the identity. -/
theorem exists_isStronglyInitial_pullback (hq : leftFibrations q) {c : P _⦋0⦌}
    (hc : IsStronglyInitial c) :
    ∃ (v : (pullback q G : SSet.{u + 1}) _⦋0⦌) (_ : IsStronglyInitial v)
      (a : Edge c ((pullback.fst q G).app _ v))
      (hv : q.app _ ((pullback.fst q G).app _ v) =
        G.app _ ((pullback.snd q G).app _ v))
      (h : (pullback.snd q G).app _ v = F.app _ (q.app _ c)),
      adj.pointHom q a hv = eqToHom (congrArg obj h.symm) := by
  have : A.Quasicategory := hA
  obtain ⟨e, he, hu⟩ := adj.isUnitTransformation.2.2 (q.app _ c)
  obtain ⟨y, a, hy, ha⟩ := hq.exists_edge_lift c e
  let v := pullbackSimplex (f := q) (g := G) y (F.app _ (q.app _ c)) hy
  have hv₁ : (pullback.fst q G).app _ v = y := fst_pullbackSimplex _ _ hy
  have hv₂ : (pullback.snd q G).app _ v = F.app _ (q.app _ c) :=
    snd_pullbackSimplex _ _ hy
  let a' : Edge c ((pullback.fst q G).app _ v) := a.ofEq rfl hv₁.symm
  have hv : q.app _ ((pullback.fst q G).app _ v) =
      G.app _ ((pullback.snd q G).app _ v) := by rw [hv₁, hv₂]; exact hy
  have : Quasicategory (nerve C : SSet.{u + 1}) := inferInstance
  have key : ∀ (d : (nerve C) _⦋0⦌) (h : d = F.app _ (q.app _ c))
      (e' : Edge (q.app _ c) (G.app _ d)), e'.edge = e.edge →
        IsUniversalArrow G e' := by
    intro d h e' he'
    subst h
    rw [Edge.ext he']
    exact hu
  let e' : Edge (q.app _ c) (G.app _ ((pullback.snd q G).app _ v)) :=
    e.ofEq rfl (congrArg (G.app _) hv₂.symm)
  refine ⟨v, isStronglyInitial_pullback_of_edge hq hc v a' e' ha.symm (key _ hv₂ e' rfl),
    a', hv, hv₂, ?_⟩
  -- the left triangle at the image of `c`
  obtain ⟨σ, s₂, s₀, s₁⟩ := adj.left_triangle
  let R := q.app _ c
  let T := SSet.yonedaEquiv (lift (SSet.const R) (𝟙 Δ[2]) ≫ σ)
  have face : ∀ (i : Fin 3) (d : A ⊗ Δ[1] ⟶ (nerve C : SSet.{u + 1})),
      (A ◁ stdSimplex.δ i) ≫ σ = d →
        (nerve C : SSet.{u + 1}).δ i T =
          SSet.yonedaEquiv (lift (SSet.const R) (𝟙 Δ[1]) ≫ d) := fun i d hd => by
    refine (yonedaEquiv_δ_comp i _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [← hd, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ σ) (lift_const_comp_whiskerLeft_δ R i).symm
  let f := (a'.map (q ≫ F)).ofEq rfl (congrArg (F.app _) hv)
  let g := InfinityCat.componentEdge (X := (nerve C : SSet.{u + 1})) (Y := nerve C)
    adj.counit adj.ι₀_counit adj.ι₁_counit ((pullback.snd q G).app _ v)
  let i := (Edge.id (F.app _ R)).ofEq (X := (nerve C : SSet.{u + 1})) rfl hv₂.symm
  have t : Edge.CompStruct f g i := Edge.CompStruct.mk T ?_ ?_ ?_
  · exact (hom_comp t).trans (hom_eq_eqToHom i hv₂.symm (Edge.id_edge _))
  · refine (face 2 _ s₂).trans ?_
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ← he, ← ha]
    rfl
  · refine (face 0 _ s₀).trans ?_
    rw [← Category.assoc, lift_whiskerRight, const_comp, component_eq_app_σ]
    exact congrArg (fun z => adj.counit.app (op ⦋1⦌)
      ((nerve C : SSet.{u + 1}).σ 0 z, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))) hv₂.symm
  · refine (face 1 _ s₁).trans ?_
    rw [component_fst_comp]
    rfl

/-- An edge from the initial vertex of the base change carries the map of the category. -/
theorem pointHom_eq_snd {c : P _⦋0⦌} (hc : IsStronglyInitial c)
    {v v' : (pullback q G : SSet.{u + 1}) _⦋0⦌} (a : Edge c ((pullback.fst q G).app _ v))
    (hv : q.app _ ((pullback.fst q G).app _ v) =
      G.app _ ((pullback.snd q G).app _ v))
    (hv' : q.app _ ((pullback.fst q G).app _ v') =
      G.app _ ((pullback.snd q G).app _ v'))
    (e : Edge v v') (a' : Edge c ((pullback.fst q G).app _ v')) :
    adj.pointHom q a' hv' =
      adj.pointHom q a hv ≫ hom (e.map (pullback.snd q G)) := by
  obtain ⟨t⟩ := hc.nonempty_compStruct a (e.map (pullback.fst q G)) a'
  rw [adj.pointHom_comp q t hv']
  let ψ := e.map (pullback.snd q G)
  have nat : hom ((ψ.map G).map F) ≫ adj.counitHom _ = adj.counitHom _ ≫ hom ψ :=
    InfinityCat.homEquiv_map_comp_componentEdge (D := C)
      (X := (nerve C : SSet.{u + 1})) adj.counit adj.ι₀_counit adj.ι₁_counit ψ
  have h : hom ((((e.map (pullback.fst q G)).map q).map F).ofEq rfl (congrArg (F.app _) hv')) =
      eqToHom (congrArg (fun z => obj (F.app _ z)) hv) ≫ hom ((ψ.map G).map F) := by
    refine (hom_congr ((((e.map (pullback.fst q G)).map q).map F).ofEq rfl
        (congrArg (F.app _) hv')) ((ψ.map G).map F) (congrArg (F.app _) hv) rfl
      (congrArg (fun z => F.app (op ⦋1⦌) z) (app_fst_pullback q G e.edge))).trans ?_
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  have h' : hom (((a.map q).map F).ofEq rfl (congrArg (F.app _) hv)) =
      hom ((a.map q).map F) ≫ eqToHom (congrArg (fun z => obj (F.app _ z)) hv) := by
    refine (hom_congr (((a.map q).map F).ofEq rfl (congrArg (F.app _) hv)) ((a.map q).map F) rfl
      (congrArg (F.app _) hv).symm rfl).trans ?_
    exact Category.id_comp _
  rw [pointHom, pointHom, h, h', Category.assoc, Category.assoc, Category.assoc, nat]

variable {q} (hq : leftFibrations q) {c : P _⦋0⦌} (hc : IsStronglyInitial c)

include hq hc

/-- **Every map to `b` is the map of a point over its image.** -/
theorem exists_pointHom_eq {b : (nerve C) _⦋0⦌}
    (ψ : obj (F.app _ (q.app _ c)) ⟶ obj b) :
    ∃ (y : P _⦋0⦌) (hy : q.app _ y = G.app _ b) (a : Edge c y),
      adj.pointHom q a hy = ψ := by
  obtain ⟨v, -, a₀, hv, h, ha₀⟩ := adj.exists_isStronglyInitial_pullback q hq hc
  have hsnd : leftFibrations (pullback.snd q G) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hq
  obtain ⟨v', e, hv', he⟩ := hsnd.exists_edge_lift v
    (NerveEdge.mk (eqToHom (congrArg NerveEdge.obj h) ≫ ψ))
  subst hv'
  have hy : q.app _ ((pullback.fst q G).app _ v') =
      G.app _ ((pullback.snd q G).app _ v') :=
    app_fst_pullback q G v'
  obtain ⟨a⟩ := hc.nonempty_edge ((pullback.fst q G).app _ v')
  refine ⟨_, hy, a, ?_⟩
  rw [adj.pointHom_eq_snd q hc a₀ hv hy e a, ha₀,
    show e.map (pullback.snd q G) =
      NerveEdge.mk (eqToHom (congrArg NerveEdge.obj h) ≫ ψ) from Edge.ext he,
    hom_mk, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **Two points with the same map are joined by a vertical edge.** -/
theorem exists_edge_of_pointHom_eq {y y' : P _⦋0⦌} (a : Edge c y) (a' : Edge c y')
    {b : (nerve C) _⦋0⦌} (hy : q.app _ y = G.app _ b) (hy' : q.app _ y' = G.app _ b)
    (h : adj.pointHom q a hy = adj.pointHom q a' hy') :
    ∃ w : Edge y y', q.app _ w.edge = A.σ 0 (G.app _ b) := by
  obtain ⟨v, hvi, a₀, hv, hv₂, ha₀⟩ := adj.exists_isStronglyInitial_pullback q hq hc
  have hsnd : leftFibrations (pullback.snd q G) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hq
  have main : ∀ (z z' : (pullback q G : SSet.{u + 1}) _⦋0⦌)
      (_ : (pullback.fst q G).app _ z = y) (_ : (pullback.fst q G).app _ z' = y')
      (_ : (pullback.snd q G).app _ z = b) (_ : (pullback.snd q G).app _ z' = b),
      ∃ w : Edge y y', q.app _ w.edge = A.σ 0 (G.app _ b) := by
    intro z z' hz hz' hb hb'
    subst hz hz' hb
    obtain ⟨e⟩ := hvi.nonempty_edge z
    obtain ⟨e'⟩ := hvi.nonempty_edge z'
    let d := (e'.map (pullback.snd q G)).ofEq rfl hb'
    have h₁ := adj.pointHom_eq_snd q hc a₀ hv hy e a
    have hy'' : q.app _ ((pullback.fst q G).app _ z') =
        G.app _ ((pullback.snd q G).app _ z') := by rw [hy', hb']
    have h₂ := adj.pointHom_eq_snd q hc a₀ hv hy'' e' a'
    have key : ∀ (b' : (nerve C) _⦋0⦌) (hb : (pullback.snd q G).app _ z' = b')
        (hy₁ : q.app _ ((pullback.fst q G).app _ z') = G.app _ b'),
        adj.pointHom q a' hy₁ = adj.pointHom q a₀ hv ≫
          hom ((e'.map (pullback.snd q G)).ofEq rfl hb) := by
      intro b' hb hy₁
      subst hb
      exact h₂
    rw [h₁, key _ hb' hy', ha₀] at h
    have hE : e.map (pullback.snd q G) = d :=
      hom_injective ((cancel_epi _).1 h)
    obtain ⟨w, hw⟩ := hsnd.exists_edge_vertical e e' (congrArg Edge.edge hE)
    refine ⟨w.map (pullback.fst q G), ?_⟩
    refine (app_fst_pullback q G w.edge).trans ?_
    exact (congrArg (G.app _) hw).trans (σ_naturality_apply _ _ _)
  exact main (pullbackSimplex y b hy) (pullbackSimplex y' b hy') (fst_pullbackSimplex _ _ _)
    (fst_pullbackSimplex _ _ _) (snd_pullbackSimplex _ _ _) (snd_pullbackSimplex _ _ _)

include adj in
/-- **Parallel vertical edges over an image of the right adjoint are homotopic.** -/
theorem nonempty_compStruct_of_vertical {y y' : P _⦋0⦌} (w w' : Edge y y')
    {b : (nerve C) _⦋0⦌} (hy : q.app _ y = G.app _ b) (hy' : q.app _ y' = G.app _ b)
    (hw : q.app _ w.edge = A.σ 0 (G.app _ b))
    (hw' : q.app _ w'.edge = A.σ 0 (G.app _ b)) :
    Nonempty (Edge.CompStruct w (Edge.id y') w') := by
  obtain ⟨v, hvi, -⟩ := exists_isStronglyInitial_pullback adj q hq hc
  have hsnd : leftFibrations (pullback.snd q G) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hq
  let z := pullbackSimplex (f := q) (g := G) y b hy
  let z' := pullbackSimplex (f := q) (g := G) y' b hy'
  have lift₁ : ∀ w : Edge y y', q.app _ w.edge = A.σ 0 (G.app _ b) →
      ∃ e : Edge z z', (pullback.fst q G).app _ e.edge = w.edge ∧
        (pullback.snd q G).app _ e.edge = (nerve C).σ 0 b := by
    intro w hw
    have h : q.app _ w.edge = G.app _ ((nerve C).σ 0 b) :=
      hw.trans (σ_naturality_apply G 0 b).symm
    refine ⟨Edge.mk (pullbackSimplex w.edge ((nerve C).σ 0 b) h) ?_ ?_,
      fst_pullbackSimplex _ _ h, snd_pullbackSimplex _ _ h⟩
    · refine pullbackSimplex_ext ?_ ?_
      · rw [δ_naturality_apply, fst_pullbackSimplex, w.src_eq, fst_pullbackSimplex]
      · rw [δ_naturality_apply, snd_pullbackSimplex, snd_pullbackSimplex]
        exact δ_comp_σ_succ_apply (i := (0 : Fin 1)) b
    · refine pullbackSimplex_ext ?_ ?_
      · rw [δ_naturality_apply, fst_pullbackSimplex, w.tgt_eq, fst_pullbackSimplex]
      · rw [δ_naturality_apply, snd_pullbackSimplex, snd_pullbackSimplex]
        exact δ_comp_σ_self_apply (i := (0 : Fin 1)) b
  obtain ⟨e, he, he₂⟩ := lift₁ w hw
  obtain ⟨e', he', he₂'⟩ := lift₁ w' hw'
  have hb : (pullback.snd q G).app _ z = b := snd_pullbackSimplex _ _ _
  obtain ⟨t⟩ := hsnd.nonempty_compStruct_vertical (B := nerve C) hvi e e'
    (he₂.trans (congrArg _ hb.symm)) (he₂'.trans (congrArg _ hb.symm))
  refine ⟨(t.map (pullback.fst q G)).ofEq he ?_ he'⟩
  rw [Edge.map_edge, Edge.id_edge, σ_naturality_apply, fst_pullbackSimplex, Edge.id_edge]

end Adjunction

end InfinityCat
