import Canon.CobordismSingularities.Cone
import Canon.CobordismSingularities.Structured.Evaluation
import Canon.CobordismSingularities.Structured.OfFramed
import Canon.Lemmas.Bordism.Higher.LabelPart
import Canon.Lemmas.CobordismSingularities.Structured.Cone.Tuple
import Canon.Lemmas.Tangle.Higher.EmptyFibre
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Isolated singular points of two kinds

In the datum of dimension one with two labels in both codimensions and empty links the cone at a
label is a singular point with that label.  Over empty links the standard frame has one smoothing,
so the image of a cone among the bordisms of the structured datum is the cone at each smoothing.
For every datum of dimension one and length one, whatever its links, the label of a singular point
is constant along paths.

## Main definitions

* `CobordismSingularities.IsolatedPoints.datum`: two labels, the links empty.
* `CobordismSingularities.IsolatedPoints.HasPoint y p`: `p` has a singular point labelled `y`.
* `CobordismSingularities.IsolatedPoints.forgetAll Y`, `forgetAllFramed X`: the maps that forget
  every manifold.
* `CobordismSingularities.IsolatedPoints.twoCopies A`, `onCopies f g`: two copies of a diagram, and
  the map out of them given by a map on each.

## Main results

* `CobordismSingularities.IsolatedPoints.toStructuredBord_cone`: over empty links the cone goes
  to the cone.
* `CobordismSingularities.IsolatedPoints.hasPoint_congr`: the labels are constant along paths.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities.IsolatedPoints

/-- The datum of dimension one with two labels in both codimensions and every link empty. -/
def datum : SingularityDatum 1 1 where
  length_le := le_rfl
  Label _ := Bool
  link _ _ _ := ∅
  isLink _ _ := ⟨⟨fun _ => isStratum_empty _, fun _ _ _ hz => hz.elim, fun _ _ _ =>
    ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun _ _ =>
      iff_of_false (fun h => h) fun ⟨_, h, _⟩ => h⟩⟩, fun _ _ hz => hz.elim⟩

/-- Over empty links the cone at a label goes to the cone at each smoothing of the standard frame
there: the standard frame has one smoothing. -/
theorem toStructuredBord_cone {n k : ℕ} (X : SingularityDatum n (k + 1))
    (h : ∀ x j, X.link (Fin.last k) x j = ∅) (x : X.Label (Fin.last (k + 1)))
    (s : X.toStructured.smoothFrames _⦋0⦌)
    (hs : X.toStructured.forgetSmoothing.app (op ⦋0⦌) s =
      ContinuousMap.const (ExtSimplex 0) (X.labelFrame x)) :
    ((X.toStructuredBord.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
        (X.cone x) = X.toStructured.cone s := by
  have key : ∀ t : X.toStructured.smoothFrames _⦋0⦌, t.1.2 = fun _ => ∅ := fun t =>
    funext fun j => by
      obtain ⟨σ, hσ, -⟩ := t.2.1 j
      rw [hσ, Set.eq_empty_of_forall_notMem
        (s := X.toStructured.smoothingDomain _ j)
        fun p ⟨q, ⟨z, hz, _⟩, _⟩ => (h _ j).subset hz,
        Set.image_empty]
  exact (X.toStructuredTuple_cone x).trans (congrArg X.toStructured.cone
    (Subtype.ext (Prod.ext hs.symm ((key _).trans (key s).symm))))

/-- A cell has a singular point labelled `y`. -/
def HasPoint {X : SingularityDatum 1 1} {L : SimplexCategoryᵒᵖ} (y : X.Label (Fin.last 1))
    (p : ((X.toStructured.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 1))).obj L) : Prop :=
  ∃ z ∈ p.1.2.1 (Fin.last 1) (0 : Fin 1), z.2.proj.ofTopology = y

/-- The labels of the singular points of a family are those over any of its vertices. -/
theorem hasPoint_map {X : SingularityDatum 1 1} {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    (y : X.Label (Fin.last 1))
    (p : ((X.toStructured.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 1))).obj L) :
    HasPoint y (((X.toStructured.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 1))).map θ p) ↔
      HasPoint y p := by
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨_, (hz : _ ∈ p.1.2.1 (Fin.last 1) (0 : Fin 1)), h⟩
  · intro h
    have hp : IsBundleStratum 0 p.1.1 (p.1.2.1 (Fin.last 1)) := p.2.1 (Fin.last 1)
    obtain ⟨⟨r, hr⟩, -⟩ := (isBundleStratum_zero_iff _ _).1 hp
    obtain ⟨τ, -, hG⟩ := hr (0 : Fin 1)
    let U : Set (X.toStructured.bundle (Fin.last 1)).Base := {a | a.ofTopology = y}
    have : DiscreteTopology (X.toStructured.bundle (Fin.last 1)).Base :=
      inferInstanceAs (DiscreteTopology (WithDiscreteTopology (X.Label (Fin.last 1))))
    let σ : PBordSimplex r 0 1 _ L.unop.len := τ.labelPart (U := U) (isClopen_discrete U)
    by_contra hne
    obtain ⟨z, hz, hzy⟩ := h
    rw [← hG] at hz
    obtain ⟨q, rfl⟩ := hz
    have hσ : σ.M = ∅ := σ.M_eq_empty_of_forall_ne
      (ExtSimplex.map θ.unop.toOrderHom (ExtSimplex.vertex 0)) fun x hx hxs => by
        obtain ⟨hx, hxU⟩ := hx
        let w : GraphInf (EuclideanSpace ℝ (Fin (1 - ((Fin.last 1 : Fin 2) : ℕ))))
            (X.toStructured.bundle (Fin.last 1)).Fiber 1 L'.unop.len :=
          (((extendZero r x.1, (x.2.1, ExtSimplex.vertex 0)), (extendZero r 0, 0)),
            τ.total ⟨(x, 0), hx, Submodule.zero_mem _⟩)
        refine hne ⟨w, ?_, hxU⟩
        show GraphInf.map θ.unop.toOrderHom w ∈ p.1.2.1 (Fin.last 1) (0 : Fin 1)
        rw [← hG]
        refine ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, ?_⟩
        exact Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hxs)) rfl) rfl
    exact (hσ.subset (show q.1.1 ∈ σ.M from ⟨q.2.1, hzy⟩)).elim

/-- The labels of the singular points depend only on the component. -/
theorem hasPoint_congr {X : SingularityDatum 1 1} (y : X.Label (Fin.last 1))
    {p q : ((X.toStructured.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 1))) _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk q) : HasPoint y p ↔ HasPoint y q := by
  have key : ∀ x z (e : SSet.Edge x z), HasPoint y x = HasPoint y z := fun x z e => propext
    ((iff_of_eq (congrArg (HasPoint y) e.src_eq)).symm.trans ((hasPoint_map _ y e.edge).trans
      ((hasPoint_map _ y e.edge).symm.trans (iff_of_eq (congrArg (HasPoint y) e.tgt_eq)))))
  have := congrArg (SSet.π₀.lift (HasPoint y) key) h
  simpa using this

/-- The singular points of the cone at `x` are labelled `x`. -/
theorem hasPoint_toStructuredBord_cone {X : SingularityDatum 1 1} (x y : X.Label (Fin.last 1)) :
    HasPoint y (((X.toStructuredBord.app (1 : ℕ)).app (op (morphismIndex 1 1))).app (op ⦋0⦌)
      (X.cone x)) ↔ y = x := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨-, -, -, -, -, h⟩ := (X.coneGraphs_last x (0 : Fin 1)).subset hz
    exact congrArg (fun a => a.proj.ofTopology) h
  · rintro rfl
    refine ⟨((((0 : ℕ → ℝ), ((fun _ => 1 / 2 : Fin 1 → ℝ), ExtSimplex.vertex 0)),
        ((0 : ℕ → ℝ), (0 : Fin 1 → ℝ))),
      ⟨WithTopology.toTopology ⊥ y, vertexFrame X.length_le 0⟩),
      (X.coneGraphs_last y (0 : Fin 1)).symm.subset
        ⟨rfl, fun d => ?_, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩, rfl⟩
    rw [(SingularityDatum.coneIntervals_span d _).1, (SingularityDatum.coneIntervals_span d _).2]
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The map of the bordisms of a datum to themselves that forgets every manifold. -/
noncomputable def forgetAll {n k : ℕ} (Y : StructuredSingularityDatum n k) : Y.bord ⟶ Y.bord where
  app m := Y.bord.map (SegalGamma.ofFun (m := m) (m' := m) fun _ => 0)
  naturality m m' f := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg Y.bord.map (SegalGamma.hom_ext fun t => ?_)
    have hz : ∀ (a : SegalGamma) (x : Fin (Nat.succ a)),
        (SegalGamma.ofFun (m := a) (m' := a) fun _ => 0).hom.toFun x = 0 := fun a x =>
      Fin.cases rfl (fun _ => rfl) x
    exact (hz m' _).trans (((congrArg f.hom.toFun (hz m t)).trans f.hom.map_point).symm)

/-- The map of the bordisms of a framed datum to themselves that forgets every manifold. -/
noncomputable def forgetAllFramed {n k : ℕ} (X : SingularityDatum n k) : X.bord ⟶ X.bord where
  app m := X.bord.map (SegalGamma.ofFun (m := m) (m' := m) fun _ => 0)
  naturality m m' f := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg X.bord.map (SegalGamma.hom_ext fun t => ?_)
    have hz : ∀ (a : SegalGamma) (x : Fin (Nat.succ a)),
        (SegalGamma.ofFun (m := a) (m' := a) fun _ => 0).hom.toFun x = 0 := fun a x =>
      Fin.cases rfl (fun _ => rfl) x
    exact (hz m' _).trans (((congrArg f.hom.toFun (hz m t)).trans f.hom.map_point).symm)

/-- Nothing is left by the map that forgets every manifold. -/
theorem not_hasPoint_forgetAll {X : SingularityDatum 1 1} (y : X.Label (Fin.last 1))
    (p : ((X.toStructured.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 1))) _⦋0⦌) :
    ¬ HasPoint y ((((forgetAll X.toStructured).app (1 : ℕ)).app _).app (op ⦋0⦌) p) := by
  rintro ⟨z, hz, -⟩
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨h, -⟩ := Set.mem_iUnion.1 hβ
  exact (Fin.succ_ne_zero _).symm h

/-- Nothing is left by the map that forgets every framed manifold. -/
theorem not_hasPoint_toStructuredBord_forgetAllFramed {X : SingularityDatum 1 1}
    (y : X.Label (Fin.last 1))
    (p : ((X.bord.obj (1 : ℕ)).obj (op (morphismIndex 1 1))) _⦋0⦌) :
    ¬ HasPoint y (((X.toStructuredBord.app (1 : ℕ)).app _).app (op ⦋0⦌)
      ((((forgetAllFramed X).app (1 : ℕ)).app _).app (op ⦋0⦌) p)) := by
  rintro ⟨z, hz, -⟩
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨h, -⟩ := Set.mem_iUnion.1 hβ
  exact (Fin.succ_ne_zero _).symm h

/-- Two copies of a diagram. -/
def twoCopies {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  A ⋙ (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj
    { obj := fun T => T × Bool, map := fun u => ↾(Prod.map u id) })

/-- The map out of two copies that is `f` on the first and `g` on the second. -/
def onCopies {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (f g : A ⟶ B) :
    twoCopies A ⟶ B where
  app m :=
    { app := fun K =>
        { app := fun q => ↾fun p =>
            cond p.2 (((f.app m).app K).app q p.1) (((g.app m).app K).app q p.1)
          naturality := fun _ _ θ => by
            ext ⟨p, b⟩
            cases b
            · exact congrArg (fun h => h p) (congrArg ConcreteCategory.hom
                (((g.app m).app K).naturality θ))
            · exact congrArg (fun h => h p) (congrArg ConcreteCategory.hom
                (((f.app m).app K).naturality θ)) }
      naturality := fun K K' u => by
        ext q ⟨p, b⟩
        cases b
        · exact congrArg (fun h => (h.app q) p) ((g.app m).naturality u)
        · exact congrArg (fun h => (h.app q) p) ((f.app m).naturality u) }
  naturality m m' a := by
    ext K q ⟨p, b⟩
    cases b
    · exact congrArg (fun h => ((h.app K).app q) p) (g.naturality a)
    · exact congrArg (fun h => ((h.app K).app q) p) (f.naturality a)

end CobordismSingularities.IsolatedPoints
