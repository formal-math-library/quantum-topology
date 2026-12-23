import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.Filling
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.Subcategory
import Canon.Lemmas.LanglandsStatement.Whittaker.ExponentialClasses

/-!
# Lifts of the points of the de Rham prestack of the line

A dg point of the de Rham prestack of the line is a semifree algebra with a class modulo nilpotents,
which lifts to a cycle.  With one lift for each point, the displacement of the lifts along a map of
points is nilpotent in homology.

## Main definitions and results

* `LanglandsStatement.CyclePoint.lift y`: a lift of a point.
* `LanglandsStatement.CyclePoint.exists_liftedPoints`: the simplices of points consist of maps with
  nilpotent displacement.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace CoherentNerve

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]

/-- An edge of a simplex of a coherent nerve is the value at the path without further vertices. -/
theorem map_mkOfLe (n : ℕ) (S : (SimplicialNerve C) _⦋n⦌) (i j : Fin (n + 1)) (h : i ≤ j) :
    (SimplicialNerve C).map (SimplexCategory.mkOfLe i j h).op S =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁
        ((underlying (show EnrichedFunctor SSet.{u}
          (SimplicialThickening (ULift.{u} (Fin (n + 1)))) C from S)).map
            (edgePath ⟨i⟩ ⟨j⟩ h))) := by
  refine (eq_ofOrderFunctor_mk₁ _).trans ?_
  refine congrArg (fun f => (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ?_
  refine (underlying_comp_map _ _ _).trans ?_
  exact congrArg _ (underlying_functor_map_edgePath _ _ _ _)

end CoherentNerve

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

/-- Every class has a lift. -/
theorem nonempty_classLift (p : (semifreeClasses k).Elements) : Nonempty (ClassLift p) := by
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective p.2
  obtain ⟨a, rfl⟩ := RanContractible.surjective_cycleClass p.1 c
  exact ⟨⟨a, hc⟩⟩

namespace CyclePoint

/-- The reduced class of the cycle. -/
abbrev toClasses (X : CyclePoint k) : (semifreeClasses k).Elements :=
  ⟨X.alg, ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass X.alg X.cycle)⟩

/-- The dg points of the de Rham prestack of the line. -/
abbrev Points (k : Type u) [CommRing k] : SSet.{u + 1} :=
  Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham

/-- A map of algebras below a map of dg points keeps the class. -/
theorem map_toClasses {X Y : CyclePoint k} (f : X.alg ⟶ Y.alg) (ε : (Points k) _⦋1⦌)
    (h₁ : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm X.toClasses) = (Points k).δ 1 ε)
    (h₀ : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm Y.toClasses) = (Points k).δ 0 ε)
    (hf : ε.1.2 = (ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :
    (semifreeClasses k).map f X.toClasses.2 = Y.toClasses.2 := by
  obtain ⟨p, q, g, rfl⟩ := exists_linePoints_edge ε
  obtain rfl : X.toClasses = p := linePoints_injective (h₁.trans
    ((SSet.δ_naturality_apply (linePoints k) 1 _).symm.trans
      (congrArg ((linePoints k).app _) (ComposableArrows.ext₀ rfl))))
  obtain rfl : Y.toClasses = q := linePoints_injective (h₀.trans
    ((SSet.δ_naturality_apply (linePoints k) 0 _).symm.trans
      (congrArg ((linePoints k).app _) (ComposableArrows.ext₀ rfl))))
  have h : (nerveMap (CategoryOfElements.π (semifreeClasses k))).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g) = ComposableArrows.mk₁ f := ofNerve_app_injective _ _
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (linePoints_algebra k) (op ⦋1⦌)) _).symm.trans
      hf)
  have hg : g.val = f := by
    refine mk₁_injective (Eq.trans ?_ h)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact hg ▸ g.property

variable {X Y : CyclePoint k}

/-- The displacement of a map of algebras. -/
theorem shift_homEquiv' (f : X.alg ⟶ Y.alg) :
    shift X Y (homEquiv' _ _ f) = zeroCyclesMap (constants Y.alg.1 (op ⦋0⦌))
      (zeroCyclesMap (underlyingAlgMap f) X.cycle - Y.cycle) := by
  refine Eq.trans ?_ (map_sub _ _ _).symm
  refine congrArg (· - _) ?_
  have h : underlyingAlgMap f ≫ constants Y.alg.1 (op ⦋0⦌) =
      constants X.alg.1 (op ⦋0⦌) ≫ f.1.app (op ⦋0⦌) :=
    (Category.assoc _ _ _).trans (congrArg (constants X.alg.1 (op ⦋0⦌) ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (f.1.app (op ⦋0⦌) ≫ ·)
        (pointValue_comp_constants _)).trans (Category.comp_id _))))
  exact (congrArg (fun φ => zeroCyclesMap φ X.cycle) h).symm

variable [Algebra ℚ k]

/-- A map that keeps the class has nilpotent displacement. -/
theorem isNilpotent_shift {f : X.alg ⟶ Y.alg}
    (hf : (semifreeClasses k).map f X.toClasses.2 = Y.toClasses.2) :
    IsNilpotent (CommDGAlgCat.toZeroHomology _ (shift X Y (homEquiv' _ _ f))) := by
  rw [shift_homEquiv', ← zeroHomologyMap_toZeroHomology]
  refine IsNilpotent.map ?_ (zeroHomologyMap (constants Y.alg.1 (op ⦋0⦌)))
  obtain ⟨n, hn⟩ : IsNilpotent (RanContractible.cycleClass Y.alg
      (zeroCyclesMap (underlyingAlgMap f) X.cycle - Y.cycle)) := by
    refine mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    rw [map_sub, ← RanContractible.semifreePiZero_map_cycleClass]
    exact (map_sub ((CommAlgCat.toReduction k).app _).hom _ _).trans (sub_eq_zero.2 hf)
  refine ⟨n, ?_⟩
  rw [← map_pow] at hn ⊢
  exact Ideal.Quotient.eq_zero_iff_mem.2
    ((RanContractible.ker_cycleClass Y.alg).le ((RingHom.mem_ker).2 hn))

variable (k) in
/-- The dg point of the coordinate of the line. -/
abbrev universalPoint : (Points k) _⦋0⦌ :=
  (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm (linePoint k))

/-- Every dg point of the de Rham prestack of the line lifts to the line. -/
theorem exists_lift (y : (Points k) _⦋0⦌) : ∃ a : zeroCycles (simplexAlgebra y.1.2 0).1,
    (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm (toClasses ⟨simplexAlgebra y.1.2 0, a⟩)) = y ∧
      ∀ h : universalPoint k = y, a = h ▸ lineCycle k := by
  by_cases h : universalPoint k = y
  · subst h
    exact ⟨lineCycle k, rfl, fun _ => rfl⟩
  · obtain ⟨p, rfl⟩ := exists_linePoints_vertex y
    obtain ⟨a⟩ := nonempty_classLift p
    refine ⟨a.1, congrArg (fun x => (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm x)) ?_,
      fun h' => absurd h' h⟩
    exact Sigma.ext rfl (heq_of_eq a.2)

/-- A lift of a dg point of the de Rham prestack of the line to the line, which is the coordinate
at the universal point. -/
def lift (y : (Points k) _⦋0⦌) : CyclePoint k :=
  ⟨simplexAlgebra y.1.2 0, (exists_lift y).choose⟩

theorem linePoints_lift (y : (Points k) _⦋0⦌) :
    (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm (lift y).toClasses) = y :=
  (exists_lift y).choose_spec.1

variable (k) in
theorem cycle_lift_universalPoint : (lift (universalPoint k)).cycle = lineCycle k :=
  (exists_lift (universalPoint k)).choose_spec.2 rfl

/-- Nilpotence in homology can be tested at a vertex. -/
theorem isNilpotent_of_vertex {S : CommDGAlgCat.{u} k} {d : SimplexCategoryᵒᵖ} (θ : d ⟶ op ⦋0⦌)
    {z : zeroCycles ((tensorForms S).obj d)}
    (h : IsNilpotent (toZeroHomology _ (zeroCyclesMap ((tensorForms S).map θ) z))) :
    IsNilpotent (toZeroHomology _ z) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [← map_pow] at hn ⊢
  obtain ⟨y, hy, e⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hn
  obtain ⟨y', hy'⟩ := (cycleBounding S).mem_range θ (z ^ n)
    ⟨(⟨y, hy⟩ : (formsAlg S (op ⦋0⦌)).deg 1), Subtype.ext (e.trans
      (congrArg Subtype.val (map_pow (zeroCyclesMap ((tensorForms S).map θ)) z n).symm))⟩
  exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨y'.1, y'.2, congrArg Subtype.val hy'⟩

omit [Algebra ℚ k] in
/-- The class of the displacement of a map depends only on the map in homology. -/
theorem toZeroHomology_shift_congr {f g : X.alg ⟶ Y.alg}
    (h : (semifreeZeroHomology k).map f = (semifreeZeroHomology k).map g) :
    CommDGAlgCat.toZeroHomology _ (shift X Y (homEquiv' _ _ f)) =
      CommDGAlgCat.toZeroHomology _ (shift X Y (homEquiv' _ _ g)) := by
  refine (map_sub _ _ _).trans (Eq.trans ?_ (map_sub _ _ _).symm)
  refine congrArg (· - _) ?_
  exact congrArg (fun φ => φ.hom (CommDGAlgCat.toZeroHomology _
    (zeroCyclesMap (constants X.alg.1 (op ⦋0⦌)) X.cycle))) h

omit [Algebra ℚ k] in
/-- The ends of an edge of a simplex are its vertices. -/
theorem δ_map_mkOfLe {K : SSet.{u + 1}} {d : SimplexCategoryᵒᵖ} (σ : K.obj d)
    {i j : Fin (d.unop.len + 1)} (h : i ≤ j) :
    K.δ 1 (K.map (SimplexCategory.mkOfLe i j h).op σ) =
        K.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ ∧
      K.δ 0 (K.map (SimplexCategory.mkOfLe i j h).op σ) =
        K.map (SimplexCategory.const ⦋0⦌ d.unop j).op σ := by
  have key (θ : ⦋0⦌ ⟶ ⦋1⦌) (l) (hl : (θ ≫ SimplexCategory.mkOfLe i j h).toOrderHom 0 = l) :
      K.map θ.op (K.map (SimplexCategory.mkOfLe i j h).op σ) =
        K.map (SimplexCategory.const ⦋0⦌ d.unop l).op σ :=
    (Functor.map_comp_apply K _ _ σ).symm.trans (congrArg (fun φ : ⦋0⦌ ⟶ d.unop => K.map φ.op σ)
      ((SimplexCategory.eq_const_of_zero _).trans (congrArg _ hl)))
  exact ⟨key _ _ rfl, key _ _ rfl⟩

/-- The maps of a simplex of dg points have nilpotent displacement. -/
theorem isNilpotent_shift_map {d : SimplexCategoryᵒᵖ} (σ : (Points k).obj d)
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (semifreeAlgebras k).Obj) (hS : σ.1.2 = S)
    (a b : ULift.{u} (Fin (d.unop.len + 1))) {X Y : CyclePoint k}
    (hX : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm X.toClasses) =
      (Points k).map (SimplexCategory.const ⦋0⦌ d.unop a.down).op σ)
    (hY : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm Y.toClasses) =
      (Points k).map (SimplexCategory.const ⦋0⦌ d.unop b.down).op σ)
    (hX' : X.alg = S.obj ⟨a⟩) (hY' : Y.alg = S.obj ⟨b⟩)
    (e : SimplexCategoryᵒᵖ) (s : (Chains a b).obj e) :
    IsNilpotent (CommDGAlgCat.toZeroHomology _
      (shift X Y (sCast hX'.symm hY'.symm ((S.map ⟨a⟩ ⟨b⟩).app e s)))) := by
  obtain ⟨_, x⟩ := X
  obtain ⟨_, y⟩ := Y
  cases hX'
  cases hY'
  let X : CyclePoint k := ⟨S.obj ⟨a⟩, x⟩
  let Y : CyclePoint k := ⟨S.obj ⟨b⟩, y⟩
  let θ : e ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ e.unop 0).op
  let q : SimplicialThickening.mk a ⟶ SimplicialThickening.mk b := s.obj 0
  have hab : a ≤ b := q.left_le b q.right
  let p := edgePath a b hab
  have hθ : (sHom X.alg Y.alg).map θ ((S.map ⟨a⟩ ⟨b⟩).app e s) =
      homEquiv' X.alg Y.alg ((underlying S).map q) := by
    rw [underlying_map, Equiv.apply_symm_apply]
    refine (NatTrans.naturality_apply (S.map ⟨a⟩ ⟨b⟩) θ s).symm.trans ?_
    exact congrArg ((S.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hpq := map_underlying_eq_of_hom isConstantOnEdges_semifreeZeroHomology S (p := p) (q := q)
    ⟨⟨⟨fun t ht => by
      rcases ht with rfl | rfl
      exacts [q.left, q.right]⟩⟩⟩
  have hp : IsNilpotent (CommDGAlgCat.toZeroHomology _
      (shift X Y (homEquiv' X.alg Y.alg ((underlying S).map p)))) := by
    refine isNilpotent_shift (X := X) (Y := Y) (f := (underlying S).map p) ?_
    refine map_toClasses (X := X) (Y := Y) ((underlying S).map p)
      ((Points k).map (SimplexCategory.mkOfLe a.down b.down hab).op σ)
      (hX.trans (δ_map_mkOfLe σ _).1.symm) (hY.trans (δ_map_mkOfLe σ _).2.symm) ?_
    subst hS
    exact map_mkOfLe _ _ _ _ _
  refine isNilpotent_of_vertex θ ?_
  have h : CommDGAlgCat.toZeroHomology _ (zeroCyclesMap ((tensorForms Y.alg.1).map θ)
      (shift X Y ((S.map ⟨a⟩ ⟨b⟩).app e s))) = CommDGAlgCat.toZeroHomology _
        (shift X Y (homEquiv' X.alg Y.alg ((underlying S).map p))) := by
    rw [← shift_map, hθ]
    exact toZeroHomology_shift_congr hpq.symm
  exact h ▸ hp

variable (k) in
/-- The dg points of the de Rham prestack of the line, as simplices of lifted points. -/
theorem exists_liftedPoints : ∃ F : Points k ⟶ SimplicialNerve (nilpotentMaps k).Obj,
    F ≫ mapOfEnriched (nilpotentMaps k).inclusion = Prestack.dgPoints.algebra _ ∧
      ∀ y, (F.app (op ⦋0⦌) y).obj ⟨⟨0⟩⟩ = lift y := by
  obtain ⟨F, hF, hl⟩ := (nilpotentMaps k).exists_comp_mapOfEnriched_eq (K := Points k)
    (Prestack.dgPoints.algebra _) lift (fun _ _ _ => rfl) fun d σ a b e s =>
      isNilpotent_shift_map σ _ rfl a b (linePoints_lift _) (linePoints_lift _) rfl rfl e s
  refine ⟨F, hF, fun y => (hl (op ⦋0⦌) y ⟨0⟩).trans (congrArg lift ?_)⟩
  exact (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => (Points k).map φ.op y)
    (SimplexCategory.eq_const_of_zero (𝟙 _)).symm).trans (Functor.map_id_apply (Points k) _ y)

end CyclePoint

end LanglandsStatement
