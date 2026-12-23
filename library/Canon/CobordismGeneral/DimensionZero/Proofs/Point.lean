import Canon.CobordismGeneral.Assembly.Proofs.Point
import Canon.CobordismGeneral.DimensionZero.Proofs.Stages
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Loop

/-!
# The cobordism hypothesis in dimension zero for evaluation at the point

The continuous maps of simplices into `ℝ^∞` form a contractible simplicial set.  Each gives a
point of the framed bordisms of dimension zero over its parameters, and in each degree these
points generate, so the point maps locally to all bordisms: evaluation at the point is a weak
equivalence for every target, with or without duals.

## Main definitions

* `CobordismGeneral.DimensionZero.sectSet`: the simplicial set of maps into `ℝ^∞`.
* `CobordismGeneral.DimensionZero.pointsHom`: their points among the bordisms.

## Main results

* `CobordismGeneral.DimensionZero.isWeakEquivalence_evalPoint`: evaluation at the point.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set HigherCat
  HigherBord Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.DimensionZero

/-- The simplicial set of continuous maps of simplices into finitely many coordinates. -/
def sectSet : SSet.{0} where
  obj q := Sect q.unop.len
  map f := ↾(Sect.pull f.unop)
  map_id q := ConcreteCategory.hom_ext _ _ fun s => Sect.ext (ContinuousMap.ext fun t => by simp)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s =>
    Sect.ext (ContinuousMap.ext fun t => by simp)

/-- The zero map. -/
def zeroSect (l : ℕ) : Sect l :=
  ⟨ContinuousMap.const _ 0, 0, fun _ _ _ => rfl⟩

/-- The product of a map with a continuous function. -/
def scaleSect {l : ℕ} (w : C(Canon.TopologicalSimplex l, ℝ)) (s : Sect l) : Sect l where
  toFun := ⟨fun t => w t • s.toFun t, by fun_prop⟩
  exists_bound := s.exists_bound.imp fun N h t j hj => by
    change w t * s.toFun t j = 0
    rw [h t j hj, mul_zero]

/-- The weight of the last vertex of the interval along a simplex of it. -/
def weight {q : SimplexCategory} (θ : q ⟶ ⦋1⦌) : C(Canon.TopologicalSimplex q.len, ℝ) :=
  ⟨fun t => (Canon.TopologicalSimplex.map θ t).1 1,
    (continuous_apply 1).comp
      (continuous_subtype_val.comp (Canon.TopologicalSimplex.map θ).continuous)⟩

/-- Along a constant simplex the weight is that of the vertex. -/
theorem weight_const {q : SimplexCategory} (i : Fin 2) (t : Canon.TopologicalSimplex q.len) :
    weight (SimplexCategory.const q ⦋1⦌ i) t = if i = 1 then 1 else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (q.len + 1) => i) t.1 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  split_ifs with h
  · subst h
    simpa using t.2.2
  · simp [h]

/-- Weights pull back. -/
theorem weight_comp {q q' : SimplexCategory} (g : q' ⟶ q) (θ : q ⟶ ⦋1⦌)
    (t : Canon.TopologicalSimplex q'.len) :
    weight (g ≫ θ) t = weight θ (Canon.TopologicalSimplex.map g t) := by
  simp [weight]

variable {q q' : SimplexCategoryᵒᵖ}

/-- A single map as a set of one map. -/
def single (s : Sect q.unop.len) : Cloud q 1 :=
  ⟨{s}, Finset.card_singleton s, fun _ h _ h' _ _ => by
    rw [Finset.mem_singleton.1 h, Finset.mem_singleton.1 h']⟩

/-- The enumeration of a single map is the map. -/
theorem enum_single (s : Sect q.unop.len) (i : Fin 1) : (single s).enum i = s :=
  Finset.mem_singleton.1 ((single s).exists_enum.1 ⟨i, rfl⟩)

/-- A set of one map is that of its map. -/
theorem single_enum (T : Cloud q 1) : single (T.enum 0) = T := by
  refine Subtype.ext (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.2 (T.exists_enum.1 ⟨0, rfl⟩)) ?_)
  rw [T.2.1]
  exact (Finset.card_singleton _).ge

/-- Points pull back. -/
theorem element_single_map (f : q ⟶ q') (s : Sect q.unop.len) :
    (bordDiagram.obj (tupleIndex 1)).map f (single s).element =
      (single (Sect.pull f.unop s)).element := by
  refine simplex_ext (funext fun β => Set.ext fun p => ?_)
  refine (mem_parts_obj_map f (single s).element β p).trans ?_
  obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  change _ ∈ ((single s).enum 0).graph ↔ p ∈ ((single _).enum 0).graph
  rw [enum_single, enum_single, Sect.mem_graph, Sect.mem_graph]
  rfl

/-- The index of a single point and its parameters. -/
abbrev pointsDiagram : Local.Diagram 0 := Local.corep (tupleIndex 1) ⋙ tensorRight sectSet

/-- The points at the maps into `ℝ^∞`, among the bordisms. -/
def pointsHom : pointsDiagram ⟶ bordDiagram where
  app d :=
    { app := fun q => ↾fun z : (tupleIndex 1 ⟶ d) × Sect q.unop.len =>
        (bordDiagram.map z.1).app q (single z.2).element
      naturality := fun q q' f => ConcreteCategory.hom_ext _ _
        fun (z : (tupleIndex 1 ⟶ d) × Sect q.unop.len) => by
          refine Eq.trans
            (congrArg ((bordDiagram.map z.1).app q') (element_single_map f z.2).symm) ?_
          exact NatTrans.naturality_apply (bordDiagram.map z.1) f (single z.2).element }
  naturality d d' u := NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _
    fun (z : (tupleIndex 1 ⟶ d) × Sect q.unop.len) =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (bordDiagram.map_comp z.1 u) q)
        (single z.2).element)

/-- The copies of the index of a point at the maps, as the points in one degree. -/
def degreeCopies (q : SimplexCategoryᵒᵖ) :
    Local.sigmaDiagram (fun _ : Cloud q 1 => Local.corep (tupleIndex 1)) ⟶
      Local.degree pointsDiagram q where
  app d :=
    { app := fun _ => ↾fun z => ((z.2, z.1.enum 0) : (tupleIndex 1 ⟶ d) × Sect q.unop.len)
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The copies are all the points. -/
theorem isIso_degreeCopies (q : SimplexCategoryᵒᵖ) : IsIso (degreeCopies q) :=
  Local.isIso_of_bijective _ fun d _ =>
    ⟨fun ⟨T, u⟩ ⟨T', u'⟩ h => by
      obtain ⟨hu, hT⟩ : u = u' ∧ T.enum 0 = T'.enum 0 := Prod.ext_iff.1 h
      obtain rfl : T = T' := by rw [← single_enum T, ← single_enum T', hT]
      exact congrArg (Sigma.mk T) hu,
      fun z => ⟨⟨single z.2, z.1⟩, Prod.ext rfl (enum_single z.2 0)⟩⟩

/-- **The points generate the bordisms.** -/
theorem isLocal_pointsHom : Local.IsLocal pointsHom := by
  refine Local.isLocal_of_degrees _ fun q => ?_
  have := isIso_degreeCopies q
  refine (Local.isLocal_of_isIso (degreeCopies q)).of_comp_left ?_
  have e : degreeCopies q ≫ Local.degreeMap pointsHom q = cloudsHom q 1 :=
    Local.sigma_hom_ext fun T => NatTrans.ext (funext fun d => NatTrans.ext (funext fun l =>
      ConcreteCategory.hom_ext _ _ fun u => by
        change (bordDiagram.map u).app q (single (T.enum 0)).element =
          (bordDiagram.map u).app q T.element
        rw [single_enum]))
  rw [e]
  exact isLocal_sigmaDesc_single q

/-- The point with zero heights, in the points. -/
def zeroPoints : Local.corep (tupleIndex 1) ⟶ pointsDiagram where
  app d :=
    { app := fun q => ↾fun u => ((u, zeroSect q.unop.len) : (tupleIndex 1 ⟶ d) × Sect q.unop.len)
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- A point with its map scaled by the weight along a simplex of the interval. -/
def scaleAt (d : Local.Index 0) (q : SimplexCategoryᵒᵖ)
    (z : (tupleIndex 1 ⟶ d) × Sect q.unop.len) (θ : Δ[1].obj q) :
    (tupleIndex 1 ⟶ d) × Sect q.unop.len :=
  (z.1, scaleSect (weight (SSet.stdSimplex.objEquiv θ)) z.2)

/-- Scaling is natural in the parameters. -/
theorem scaleAt_map (d : Local.Index 0) (f : q ⟶ q') (z : (tupleIndex 1 ⟶ d) × Sect q.unop.len)
    (θ : Δ[1].obj q) :
    scaleAt d q' (z.1, Sect.pull f.unop z.2) (Δ[1].map f θ) =
      ((scaleAt d q z θ).1, Sect.pull f.unop (scaleAt d q z θ).2) :=
  Prod.ext rfl (Sect.ext (ContinuousMap.ext fun t =>
    congrArg (· • z.2.toFun (Canon.TopologicalSimplex.map f.unop t))
      (weight_comp f.unop (SSet.stdSimplex.objEquiv θ) t)))

/-- Scaling the maps of the points, as a homotopy. -/
def scalePoints (d : Local.Index 0) : (pointsDiagram.obj d) ⊗ Δ[1] ⟶ pointsDiagram.obj d where
  app q := ↾fun (z : (pointsDiagram.obj d).obj q × Δ[1].obj q) => scaleAt d q z.1 z.2
  naturality q q' f := by
    ext ⟨z, θ⟩
    exact scaleAt_map d f z θ

/-- Scaling by zero gives the zero point. -/
theorem ι₀_scalePoints (d : Local.Index 0) :
    SSet.ι₀ ≫ scalePoints d =
      fst ((Local.corep (tupleIndex 1)).obj d) sectSet ≫ zeroPoints.app d := by
  ext q z
  refine Prod.ext (show (_ : tupleIndex 1 ⟶ d) = _ from rfl) ?_
  refine Sect.ext (ContinuousMap.ext fun t => ?_)
  change weight (SimplexCategory.const q.unop ⦋1⦌ 0) t •
    (show (tupleIndex 1 ⟶ d) × Sect q.unop.len from z).2.toFun t = 0
  rw [weight_const, if_neg (by decide), zero_smul]

/-- Scaling by one changes nothing. -/
theorem ι₁_scalePoints (d : Local.Index 0) : SSet.ι₁ ≫ scalePoints d = 𝟙 _ := by
  ext q z
  refine Prod.ext (show (_ : tupleIndex 1 ⟶ d) = _ from rfl) ?_
  refine Sect.ext (ContinuousMap.ext fun t => ?_)
  change weight (SimplexCategory.const q.unop ⦋1⦌ 1) t •
    (show (tupleIndex 1 ⟶ d) × Sect q.unop.len from z).2.toFun t =
      (show (tupleIndex 1 ⟶ d) × Sect q.unop.len from z).2.toFun t
  rw [weight_const, if_pos rfl, one_smul]

/-- **The maps into `ℝ^∞` are contractible**: the zero point includes by a weak equivalence. -/
theorem isWeakEquivalence_zeroPoints_app (d : Local.Index 0) :
    IsWeakEquivalence (zeroPoints.app d) :=
  isWeakEquivalence_of_homotopyInverse (zeroPoints.app d)
    (fst ((Local.corep (tupleIndex 1)).obj d) sectSet) rfl
    (HomotopyClass.mk_eq_of_homotopy
      { h := scalePoints d
        h₀ := ι₀_scalePoints d
        h₁ := ι₁_scalePoints d
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          exact hx.elim })

/-- The index of a point over the bordisms. -/
def pointHom : Local.corep (tupleIndex 1) ⟶ bordDiagram :=
  zeroPoints ≫ pointsHom

/-- **The point generates the bordisms.** -/
theorem isLocal_pointHom : Local.IsLocal pointHom :=
  (Local.isLocal_of_levelwise isWeakEquivalence_zeroPoints_app).comp isLocal_pointsHom

/-- The identity of the index lies over the point. -/
theorem pointHom_app_id :
    (pointHom.app (objectIndex 0)).app (op ⦋0⦌) (𝟙 (objectIndex 0)) = continuousPoint 0 := by
  change (bordDiagram.map (𝟙 (objectIndex 0))).app (op ⦋0⦌) (single (zeroSect 0)).element = _
  rw [CategoryTheory.Functor.map_id]
  refine simplex_ext (funext fun β => Set.ext fun p => ?_)
  obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have hl : parts (single (q := op ⦋0⦌) (zeroSect 0)).element (0 : Fin 1) =
      ((single (q := op ⦋0⦌) (zeroSect 0)).enum 0).graph := rfl
  have hr : parts (d := objectIndex 0) (q := op ⦋0⦌) (continuousPoint 0) (0 : Fin 1) =
      cubeFamily 0 0 := rfl
  refine (iff_of_eq (congrArg (p ∈ ·) hl)).trans ?_
  refine Iff.trans ?_ (iff_of_eq (congrArg (p ∈ ·) hr)).symm
  rw [enum_single, Sect.mem_graph]
  exact ⟨fun h => ⟨h.symm, fun i => i.elim0⟩, fun h => h.1.symm⟩

/-- The space at an index is that of maps out of the diagram it corepresents. -/
theorem isWeakEquivalence_evalAt_id (G : Local.Diagram 0) :
    IsWeakEquivalence (coherentNat.evalAt (F := Local.corep (objectIndex 0)) (G := G)
      (objectIndex 0) (𝟙 (objectIndex 0))) :=
  UniversalElement.isWeakEquivalence_evalAt
    (P := coyoneda.obj (op (objectIndex 0)))
    { elt := 𝟙 _
      arrow := fun p => p
      map_arrow := fun p => Category.id_comp p
      arrow_map := fun f => Category.id_comp f } G

/-- **Evaluation at the point in dimension zero** is a weak equivalence, for every target. -/
theorem isWeakEquivalence_evalPoint (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0)
    (hC : IsSymmetricMonoidalComplete C) :
    IsWeakEquivalence (PBordFrGamma.evalPoint 0 C) := by
  have h := @Assembly.isWeakEquivalence_evalPoint_of_isLocal 0 (Local.corep (objectIndex 0))
    pointHom isLocal_pointHom (𝟙 (objectIndex 0)) pointHom_app_id C hC
  exact h (isWeakEquivalence_evalAt_id _)

end CobordismGeneral.DimensionZero
