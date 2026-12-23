import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Canon.Lemmas.InfinityCat.CoherentTriangle

/-!
# Tests for the 2-simplices of a coherent nerve

A 2-simplex of the homotopy coherent nerve with vertices `X`, `Y`, `Z` is the same as maps
`f : X ⟶ Y`, `g : Y ⟶ Z` and an edge of the mapping object from `X` to `Z` that ends at `f ≫ g`:

* its vertices are `X`, `Y`, `Z` (`triangle_vertices`), also for three different simplicial sets
  (`triangle_interval_vertices_ne`);
* on any linear order the functor `triangleFunctor` sends a short path over the gap to the origin
  of the edge between the two outer maps, every other path outside the gap to its map of `x`, and
  the step from a short to a long path to the edge (`triangleFunctor_values`);
* the faces of the triangle of these data are `f`, `g` and the origin of the edge
  (`triangle_faces`);
* the triangle determines the edge, which is its value on the two paths from `0` to `2`
  (`triangle_twoCell`, `triangle_inj`);
* every 2-simplex is such a triangle (`exists_eq_triangle`);
* its values on the three direct paths are `f`, `g` and the origin of the edge, and the step
  from the direct path to the path through `1` goes to the edge (`triangle_edge_values`,
  `triangle_step_value`);
* when all edges of the mapping object are constant the triangles are the commuting ones
  (`exists_triangle_iff_of_forall_constant`);
* example: the 2-simplex of two composable maps in the nerve of the underlying category is the
  triangle with the constant edge at the composite (`ofNerve_mk₂_eq_triangle`);
* the 2-simplex `homotopySimplex e` of an edge `e` is the triangle of the end of `e`, an identity
  and `e` (`homotopySimplex_eq_triangle`);
* example: in the simplicial category of simplicial sets the point, the point and the interval,
  with the two vertex maps and the identity edge of the interval, give a 2-simplex that differs
  from the one with the constant edge, so it is not the image of a chain of composable maps
  (`triangle_interval_ne`).
-/

namespace CoherentNerve.TriangleSanity

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite

universe v u

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}

/-- The vertices of the triangle of `f : X ⟶ Y` and `g : Y ⟶ Z` are `X`, `Y` and `Z`. -/
theorem triangle_vertices (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) :
    (triangle f g e he).obj ⟨⟨0⟩⟩ = X ∧ (triangle f g e he).obj ⟨⟨1⟩⟩ = Y ∧
      (triangle f g e he).obj ⟨⟨2⟩⟩ = Z :=
  ⟨rfl, rfl, rfl⟩

/-- On any linear order: a path from `i ≤ a` to `j ≥ b` that avoids `c` goes to the composite of
`i ≤ a`, the origin of `e` and `b ≤ j`; any path not over the gap goes to the map `i ≤ j`; the
map from a short path to a long one goes to `e`. -/
theorem triangleFunctor_values {J : Type v} [LinearOrder J] (x : J ⥤ C) {a b c : J}
    (e : (sHom (x.obj a) (x.obj b)) _⦋1⦌) (hac : a < c) (hcb : c < b)
    (gap : ∀ j : J, j ≤ a ∨ j = c ∨ b ≤ j)
    (he : (sHom (x.obj a) (x.obj b)).δ 0 e =
      homEquiv' _ _ (x.map (homOfLE (hac.le.trans hcb.le)))) :
    (∀ {i j : SimplicialThickening J} (h : i.as ≤ a ∧ b ≤ j.as) (p : i ⟶ j), c ∉ p.I →
      (underlying (triangleFunctor x e hac hcb gap he)).map p = x.map (homOfLE h.1) ≫
        (homEquiv' _ _).symm ((sHom _ _).δ 1 e) ≫ x.map (homOfLE h.2)) ∧
    (∀ {i j : SimplicialThickening J}, ¬ (i.as ≤ a ∧ b ≤ j.as) → ∀ p : i ⟶ j,
      (underlying (triangleFunctor x e hac hcb gap he)).map p =
        x.map (homOfLE (SimplicialThickening.Path.le p))) ∧
    ∀ {p q : (SimplicialThickening.mk a) ⟶ ⟨b⟩} (h : p ⟶ q), c ∉ p.I → c ∈ q.I →
      ((triangleFunctor x e hac hcb gap he).map ⟨a⟩ ⟨b⟩).app (op ⦋1⦌)
        (ComposableArrows.mk₁ h) = e :=
  ⟨fun h p hp => underlying_triangleFunctor_map_of_not_mem x e hac hcb gap he h p hp,
    fun h p => underlying_triangleFunctor_map_of_not x e hac hcb gap he h p,
    fun h hp hq => triangleFunctor_map_app_mk₁ x e hac hcb gap he h hp hq⟩

theorem triangle_faces (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) :
    (SimplicialNerve C).δ 2 (triangle f g e he) =
        (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
      (SimplicialNerve C).δ 0 (triangle f g e he) =
        (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∧
      (SimplicialNerve C).δ 1 (triangle f g e he) =
        (ofNerve C).app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((homEquiv' X Z).symm ((sHom X Z).δ 1 e))) :=
  ⟨δ_two_triangle f g e he, δ_zero_triangle f g e he, δ_one_triangle f g e he⟩

theorem triangle_twoCell (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) : twoCell (triangle f g e he) = e :=
  twoCell_triangle f g e he

theorem triangle_inj (f : X ⟶ Y) (g : Y ⟶ Z) (e e' : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g))
    (he' : (sHom X Z).δ 0 e' = homEquiv' X Z (f ≫ g)) :
    triangle f g e he = triangle f g e' he' ↔ e = e' :=
  ⟨triangle_injective f g he he', fun h => by subst h; rfl⟩

theorem exists_eq_triangle
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C) :
    ∃ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
      (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)), S = triangle f g e he :=
  ⟨_, _, _, edge₀₁ S, edge₁₂ S, twoCell S, δ_zero_twoCell S, eq_triangle S⟩

theorem triangle_congr {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {e e' : (sHom X Z) _⦋1⦌}
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g))
    (he' : (sHom X Z).δ 0 e' = homEquiv' X Z (f' ≫ g'))
    (h₁ : f = f') (h₂ : g = g') (h₃ : e = e') : triangle f g e he = triangle f' g' e' he' := by
  subst h₁ h₂ h₃
  rfl

theorem δ_zero_constSimplex (f : X ⟶ Z) :
    (sHom X Z).δ 0 (constSimplex f (op ⦋1⦌)) = homEquiv' X Z f :=
  (map_constSimplex f _).trans (constSimplex_zero f)

theorem ofNerve_mk₂_eq_triangle (f : X ⟶ Y) (g : Y ⟶ Z) :
    (ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f g) =
      triangle f g (constSimplex (f ≫ g) (op ⦋1⦌)) (δ_zero_constSimplex (f ≫ g)) := by
  refine (eq_triangle _).trans (triangle_congr _ _ ?_ ?_ ?_)
  · exact underlying_ofOrderFunctor_map_edgePath (down.{v} 2 ⋙ ComposableArrows.mk₂ f g) ⟨0⟩ ⟨1⟩
      (by decide : (0 : Fin 3) ≤ 1)
  · exact underlying_ofOrderFunctor_map_edgePath (down.{v} 2 ⋙ ComposableArrows.mk₂ f g) ⟨1⟩ ⟨2⟩
      (by decide : (1 : Fin 3) ≤ 2)
  · exact constMap_app (down.{v} 2 ⋙ ComposableArrows.mk₂ f g) ⟨⟨0⟩⟩ ⟨⟨2⟩⟩
      (by decide : (0 : Fin 3) ≤ 2) (op ⦋1⦌) (ComposableArrows.mk₁ shortToLong.{v})

/-- When every edge of the mapping object from `X` to `Z` is constant, as for a category with
discrete mapping objects, there is a triangle with edges `f`, `g` and long edge `h` exactly when
the triangle of maps commutes. -/
theorem exists_triangle_iff_of_forall_constant
    (hd : ∀ e : (sHom X Z) _⦋1⦌, ∃ k : X ⟶ Z, e = constSimplex k (op ⦋1⦌))
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) :
    (∃ (e : (sHom X Z) _⦋1⦌) (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)),
      (SimplicialNerve C).δ 1 (triangle f g e he) =
        (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ h)) ↔ h = f ≫ g := by
  have h1 : ∀ k : X ⟶ Z, (sHom X Z).δ 1 (constSimplex k (op ⦋1⦌)) = homEquiv' X Z k := fun k =>
    (map_constSimplex k _).trans (constSimplex_zero k)
  constructor
  · rintro ⟨e, he, hδ⟩
    obtain ⟨k, rfl⟩ := hd e
    have hk : k = f ≫ g :=
      (homEquiv' X Z).injective ((δ_zero_constSimplex k).symm.trans he)
    rw [δ_one_triangle, h1, Equiv.symm_apply_apply] at hδ
    have hinj := ofNerve_app_injective (C := C) (op ⦋1⦌) hδ
    have h2 : k = h := by
      have hF : (ComposableArrows.mk₁ k : ComposableArrows C 1) = ComposableArrows.mk₁ h := hinj
      exact eq_of_heq (Functor.hcongr_hom hF (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    exact h2.symm.trans hk
  · rintro rfl
    refine ⟨constSimplex (f ≫ g) (op ⦋1⦌), δ_zero_constSimplex (f ≫ g), ?_⟩
    rw [δ_one_triangle, h1, Equiv.symm_apply_apply]

theorem twoCell_homotopySimplex (e : (sHom X Y) _⦋1⦌) : twoCell (homotopySimplex e) = e := by
  refine (homotopyMap_app_of (homotopyChain e) (a := ⟨0⟩) (b := ⟨1⟩) e
    (i := ⟨⟨0⟩⟩) (j := ⟨⟨2⟩⟩) ⟨le_rfl, (by decide : (1 : Fin 3) ≤ 2)⟩ (op ⦋1⦌)
    (ComposableArrows.mk₁ shortToLong.{v})).trans ?_
  unfold homotopyApp
  have hi : (indicatorMap (⟨1⟩ : ULift.{v} (Fin 3)) e ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (op ⦋1⦌)
      (ComposableArrows.mk₁ shortToLong.{v}) = e := by
    change (sHom X Y).map (pathIndicator (⟨1⟩ : ULift.{v} (Fin 3))
      (ComposableArrows.mk₁ shortToLong.{v})).op e = e
    rw [pathIndicator_mk₁ _ _ one_not_mem_shortPath one_mem_longPath, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have h2 : (homotopyChain e).map (homOfLE (by decide : (⟨1⟩ : ULift.{v} (Fin 3)) ≤ ⟨2⟩)) =
      𝟙 Y := rfl
  have h1 : (homotopyChain e).map (homOfLE (le_refl (⟨0⟩ : ULift.{v} (Fin 3)))) = 𝟙 X :=
    (homotopyChain e).map_id _
  refine (congrArg (fun t => (sHomComp _ _ _).app (op ⦋1⦌) (constSimplex _ (op ⦋1⦌),
    (sHomComp _ _ _).app (op ⦋1⦌) (t, constSimplex _ (op ⦋1⦌)))) hi).trans ?_
  exact (congrArg₂ (fun p q => (sHomComp X X Y).app (op ⦋1⦌) (constSimplex p (op ⦋1⦌),
    (sHomComp X Y Y).app (op ⦋1⦌) (e, constSimplex q (op ⦋1⦌)))) h1 h2).trans
    ((sHomComp_constSimplex_id_left _ _).trans (sHomComp_constSimplex_id_right _ _))

theorem homotopySimplex_eq_triangle (e : (sHom X Y) _⦋1⦌) :
    homotopySimplex e = triangle ((homEquiv' X Y).symm ((sHom X Y).δ 0 e)) (𝟙 Y) e
      (by rw [Category.comp_id, Equiv.apply_symm_apply]) := by
  refine (eq_triangle _).trans (triangle_congr _ _ ?_ ?_ (twoCell_homotopySimplex e))
  · refine (underlying_homotopyFunctor_map_of_mem (homotopyChain e) (a := ⟨0⟩) (b := ⟨1⟩) e
      up_zero_lt_one.{v} up_le_zero_or_one_le.{v} (i := ⟨⟨0⟩⟩) (j := ⟨⟨1⟩⟩) ⟨le_rfl, le_rfl⟩
      (edgePath (⟨0⟩ : ULift.{v} (Fin 3)) ⟨1⟩ (by decide : (0 : Fin 3) ≤ 1))
      (Or.inr rfl)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  · exact underlying_homotopyFunctor_map_of_not (homotopyChain e) (a := ⟨0⟩) (b := ⟨1⟩) e
      up_zero_lt_one.{v} up_le_zero_or_one_le.{v}
      (fun h => absurd h.1 (by decide : ¬ (1 : Fin 3) ≤ 0)) _

/-- The values of the triangle on single paths: the steps `0 → 1` and `1 → 2` go to `f` and `g`,
the direct path `0 → 2` to the origin of `e`. -/
theorem triangle_edge_values (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) :
    (underlying (triangle f g e he)).map
        (edgePath (⟨0⟩ : ULift.{v} (Fin 3)) ⟨1⟩ (by decide : (0 : Fin 3) ≤ 1)) = f ∧
      (underlying (triangle f g e he)).map
        (edgePath (⟨1⟩ : ULift.{v} (Fin 3)) ⟨2⟩ (by decide : (1 : Fin 3) ≤ 2)) = g ∧
      (underlying (triangle f g e he)).map
        (edgePath (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩ (by decide : (0 : Fin 3) ≤ 2)) =
          (homEquiv' X Z).symm ((sHom X Z).δ 1 e) := by
  refine ⟨?_, ?_, ?_⟩
  · exact underlying_triangleFunctor_map_of_not (triangleChain f g) (a := ⟨0⟩) (c := ⟨1⟩)
      (b := ⟨2⟩) e up_zero_lt_one.{v} up_one_lt_two.{v} up_le_zero_or_eq_one_or_two_le.{v} he
      (fun h => absurd h.2 (by decide : ¬ (2 : Fin 3) ≤ 1)) _
  · exact underlying_triangleFunctor_map_of_not (triangleChain f g) (a := ⟨0⟩) (c := ⟨1⟩)
      (b := ⟨2⟩) e up_zero_lt_one.{v} up_one_lt_two.{v} up_le_zero_or_eq_one_or_two_le.{v} he
      (fun h => absurd h.1 (by decide : ¬ (1 : Fin 3) ≤ 0)) _
  · exact (underlying_triangleFunctor_map_of_not_mem (triangleChain f g) (a := ⟨0⟩) (c := ⟨1⟩)
      (b := ⟨2⟩) e up_zero_lt_one.{v} up_one_lt_two.{v} up_le_zero_or_eq_one_or_two_le.{v} he
      ⟨le_rfl, le_rfl⟩ _ one_not_mem_shortPath).trans
      ((Category.id_comp _).trans (Category.comp_id _))

/-- The triangle sends the map from a path `0 → 2` that avoids `1` to a path through `1` to the
homotopy `e` itself, so the homotopy runs from the direct edge to the composite. -/
theorem triangle_step_value (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g))
    {p q : (SimplicialThickening.mk (⟨0⟩ : ULift.{v} (Fin 3))) ⟶ ⟨⟨2⟩⟩} (h : p ⟶ q)
    (hp : (⟨1⟩ : ULift.{v} (Fin 3)) ∉ p.I) (hq : (⟨1⟩ : ULift.{v} (Fin 3)) ∈ q.I) :
    ((triangle f g e he).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (op ⦋1⦌) (ComposableArrows.mk₁ h) = e :=
  triangleFunctor_map_app_mk₁ (triangleChain f g) (a := ⟨0⟩) (c := ⟨1⟩) (b := ⟨2⟩) e
    up_zero_lt_one.{v} up_one_lt_two.{v} up_le_zero_or_eq_one_or_two_le.{v} he h hp hq

/-- The vertex `1` of the interval, as a map from the point. -/
def intervalEnd : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}) ⟶ SSet.stdSimplex.obj ⦋1⦌ :=
  SSet.stdSimplex.δ 0

/-- The identity edge of the interval, as an edge of the simplicial set of maps from the point. -/
def intervalEdge :
    (sHom (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}) (SSet.stdSimplex.obj ⦋1⦌)) _⦋1⦌ where
  app _ a := ↾fun _ => SSet.stdSimplex.objEquiv.symm a.unop
  naturality _ _ := rfl

theorem intervalEdge_end :
    (sHom (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}) (SSet.stdSimplex.obj ⦋1⦌)).δ 0 intervalEdge =
      homEquiv' _ _ (𝟙 _ ≫ intervalEnd) := by
  refine Functor.functorHom_ext fun c a => ConcreteCategory.hom_ext _ _ fun x => ?_
  apply SSet.stdSimplex.objEquiv.injective
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  exact congrArg (SimplexCategory.δ (n := 0) 0).toOrderHom (Subsingleton.elim (α := Fin 1) _ _)

/-- The triangle of the point, the point and the interval has two different first vertices and
end vertex. -/
theorem triangle_interval_vertices_ne :
    (triangle (𝟙 _) intervalEnd intervalEdge intervalEdge_end).obj ⟨⟨1⟩⟩ ≠
      (triangle (𝟙 _) intervalEnd intervalEdge intervalEdge_end).obj ⟨⟨2⟩⟩ := by
  intro h
  have h0 : ∀ u w : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}).obj (op ⦋0⦌), u = w := fun u w =>
    SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _)))
  change (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}) = SSet.stdSimplex.obj ⦋1⦌ at h
  rw [h] at h0
  exact absurd (congrArg (fun s => (SSet.stdSimplex.objEquiv s).toOrderHom 0)
    (h0 (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))) (by decide)

theorem triangle_interval_ne :
    triangle (𝟙 _) intervalEnd intervalEdge intervalEdge_end ≠
      triangle (𝟙 _) intervalEnd (constSimplex (𝟙 _ ≫ intervalEnd) (op ⦋1⦌))
        (δ_zero_constSimplex _) := by
  intro h
  have h1 := triangle_injective _ _ intervalEdge_end (δ_zero_constSimplex _) h
  have h2 := ConcreteCategory.congr_hom (Functor.HomObj.congr_app h1 (op ⦋1⦌) (𝟙 _))
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
  have h3 := congrArg (fun s => (SSet.stdSimplex.objEquiv s).toOrderHom 0) h2
  exact absurd h3 (by decide)

end CoherentNerve.TriangleSanity
