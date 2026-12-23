import Canon.InfinityCat.CoherentNerve

/-!
# The 2-simplex of a coherent nerve given by two maps and a homotopy

For a simplicial category `C`, this file builds the 2-simplex of the homotopy coherent nerve
given by maps `f : X ⟶ Y` and `g : Y ⟶ Z` and an edge `e` of the mapping object from `X` to `Z`
that ends at the composite `f ≫ g`.

* `CoherentNerve.triangleFunctor x e hac hcb gap he`: for a functor `x : J ⥤ C` on a linear
  order, elements `a < c < b` with no other element between `a` and `b`, and an edge `e` of the
  mapping object from `x.obj a` to `x.obj b` that ends at the map `a ≤ b`, the simplicial
  functor on the simplicial thickening of `J` that agrees with `x` except on the paths from
  below `a` to above `b` that avoid `c`, which go through the origin of `e`.
* `CoherentNerve.triangle f g e he`: the 2-simplex with edges `f`, `g` and homotopy `e`.

Its faces and the proof that every 2-simplex is of this form are in
`Canon.Lemmas.InfinityCat.CoherentTriangle`.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

variable {J : Type v} [LinearOrder J]

open Classical in
/-- If every path of a chain contains the element `c`, the map to `⦋1⦌` that records which
paths contain `c` is constant at `1`: it factors through the vertex `1` of `⦋1⦌`. -/
theorem pathIndicator_of_forall_mem (c : J) {i j : SimplicialThickening J} {m : ℕ}
    (σ : ComposableArrows (i ⟶ j) m) (h : ∀ l, c ∈ (σ.obj l).I) :
    pathIndicator c σ = (⦋m⦌).const ⦋0⦌ 0 ≫ SimplexCategory.δ (n := 0) 0 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
  change (if c ∈ (σ.obj l).I then (1 : Fin 2) else 0) = _
  rw [if_pos (h l)]
  rfl

/-- The simplex of an edge `e` of a mapping object read along a chain of paths all of which
contain `c` is the constant simplex at the end of `e`. -/
theorem indicatorMap_app_of_forall_mem (c : J) {P Q : C} (e : (sHom P Q) _⦋1⦌) (f : P ⟶ Q)
    (he : (sHom P Q).δ 0 e = homEquiv' P Q f) {i j : SimplicialThickening J}
    (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d)
    (h : ∀ l, c ∈ ((σ : ComposableArrows (i ⟶ j) d.unop.len).obj l).I) :
    (indicatorMap c e i j).app d σ = constSimplex f d := by
  change (sHom P Q).map (pathIndicator c (m := d.unop.len) σ).op e = _
  rw [pathIndicator_of_forall_mem c _ h, op_comp]
  unfold constSimplex
  rw [← he]
  exact Functor.map_comp_apply (sHom P Q) _ _ e

section Triangle

variable (x : J ⥤ C) {a b : J} (c : J) (e : (sHom (x.obj a) (x.obj b)) _⦋1⦌)

/-- The simplex of the mapping object from `x.obj i` to `x.obj j` obtained from a simplex `σ`
of the mapping object from `i` to `j` of the simplicial thickening of `J`, for `i ≤ a` and
`b ≤ j`: the composite of the constant simplex at the map `i ≤ a`, the simplex of the edge `e`
read along `σ` through the paths that contain `c`, and the constant simplex at the map
`b ≤ j`. -/
noncomputable def triangleApp {i j : SimplicialThickening J} (h : i.as ≤ a ∧ b ≤ j.as)
    (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d) : (sHom (x.obj i.as) (x.obj j.as)).obj d :=
  (sHomComp _ _ _).app d (constSimplex (x.map (homOfLE h.1)) d,
    (sHomComp _ _ _).app d ((indicatorMap c e i j).app d σ, constSimplex (x.map (homOfLE h.2)) d))

/-- The simplices `triangleApp` are compatible with the simplicial operators. -/
theorem map_triangleApp {i j : SimplicialThickening J} (h : i.as ≤ a ∧ b ≤ j.as)
    {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') (σ : (i ⟶[SSet] j).obj d) :
    (sHom (x.obj i.as) (x.obj j.as)).map g (triangleApp x c e h d σ) =
      triangleApp x c e h d' ((i ⟶[SSet] j).map g σ) := by
  unfold triangleApp
  rw [map_sHomComp, map_sHomComp, map_constSimplex, map_constSimplex,
    show (sHom _ _).map g ((indicatorMap c e i j).app d σ) =
      (indicatorMap c e i j).app d' ((i ⟶[SSet] j).map g σ) from
      (NatTrans.naturality_apply (indicatorMap c e i j) g σ).symm]

/-- In dimension zero `triangleApp` is the composite of the map `i ≤ a`, a vertex of the edge
`e` and the map `b ≤ j`. -/
theorem triangleApp_zero {i j : SimplicialThickening J} (h : i.as ≤ a ∧ b ≤ j.as)
    (σ : (i ⟶[SSet] j).obj (op ⦋0⦌)) :
    triangleApp x c e h (op ⦋0⦌) σ = homEquiv' _ _ (x.map (homOfLE h.1) ≫
      (homEquiv' _ _).symm ((indicatorMap c e i j).app (op ⦋0⦌) σ) ≫ x.map (homOfLE h.2)) := by
  rw [homEquiv'_comp, homEquiv'_comp, Equiv.apply_symm_apply]
  unfold triangleApp
  rw [constSimplex_zero, constSimplex_zero]

open Classical in
/-- The map from the mapping object from `i` to `j` of the simplicial thickening of `J` to the
mapping object from `x.obj i` to `x.obj j` defined by a functor `x : J ⥤ C`, an element `c` and
an edge `e` of the mapping object from `x.obj a` to `x.obj b`: for `i ≤ a` and `b ≤ j` it
composes the edge `e`, read on a chain of paths through the paths that contain `c`, with the
maps `i ≤ a` and `b ≤ j`; otherwise it is constant at the map `i ≤ j`. -/
noncomputable def triangleMap (i j : SimplicialThickening J) :
    (i ⟶[SSet] j) ⟶ sHom (x.obj i.as) (x.obj j.as) :=
  if h : i.as ≤ a ∧ b ≤ j.as then
    { app := fun d => ↾fun σ => triangleApp x c e h d σ
      naturality := fun d d' g => by
        ext σ
        exact (map_triangleApp x c e h g σ).symm }
  else constMap x i j

/-- For `i ≤ a` and `b ≤ j` the map `triangleMap` is given by `triangleApp`. -/
theorem triangleMap_app_of {i j : SimplicialThickening J} (h : i.as ≤ a ∧ b ≤ j.as)
    (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d) :
    (triangleMap x c e i j).app d σ = triangleApp x c e h d σ := by
  unfold triangleMap
  rw [dif_pos h]
  rfl

/-- Unless `i ≤ a` and `b ≤ j` the map `triangleMap` is the constant map. -/
theorem triangleMap_of_not {i j : SimplicialThickening J} (h : ¬ (i.as ≤ a ∧ b ≤ j.as)) :
    triangleMap x c e i j = constMap x i j := by
  unfold triangleMap
  rw [dif_neg h]

/-- Unless `i ≤ a` and `b ≤ j` the map `triangleMap` takes the constant simplex at the map
`i ≤ j` as its value. -/
theorem triangleMap_app_of_not {i j : SimplicialThickening J} (h : ¬ (i.as ≤ a ∧ b ≤ j.as))
    (hij : i.as ≤ j.as) (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d) :
    (triangleMap x c e i j).app d σ = constSimplex (x.map (homOfLE hij)) d := by
  rw [triangleMap_of_not x c e h]
  rfl

variable {c}

/-- The simplicial functor from the simplicial thickening of `J` to `C` defined by a functor
`x : J ⥤ C`, elements `a < c < b` of `J` such that `c` is the only element strictly between
`a` and `b`, and an edge `e` of the mapping object from `x.obj a` to `x.obj b` whose end is the
image under `x` of the map `a ≤ b`.  On objects it is `x`; on the mapping object from `i` to
`j` it is constant at the map `i ≤ j` unless `i ≤ a` and `b ≤ j`, where a path that contains
`c` goes to the map `i ≤ j` and a path that avoids `c` goes to the composite of `i ≤ a`, the
origin of `e`, and `b ≤ j`. -/
noncomputable def triangleFunctor (hac : a < c) (hcb : c < b)
    (gap : ∀ j : J, j ≤ a ∨ j = c ∨ b ≤ j)
    (he : (sHom (x.obj a) (x.obj b)).δ 0 e =
      homEquiv' _ _ (x.map (homOfLE (hac.le.trans hcb.le)))) :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) C where
  obj i := x.obj i.as
  map i j := triangleMap x c e i j
  map_id i := by
    rw [triangleMap_of_not x c e (fun h => absurd (h.2.trans h.1) (not_le.2 (hac.trans hcb)))]
    exact (ofOrderFunctor x).map_id i
  map_comp i j k := by
    ext d ⟨σ, τ⟩
    have hij : i.as ≤ j.as := SimplicialThickening.Path.le (σ.obj 0)
    have hjk : j.as ≤ k.as := SimplicialThickening.Path.le (τ.obj 0)
    have hab : a < b := hac.trans hcb
    change (triangleMap x c e i k).app d ((eComp SSet i j k).app d (σ, τ)) =
      (sHomComp _ _ _).app d ((triangleMap x c e i j).app d σ, (triangleMap x c e j k).app d τ)
    by_cases h : i.as ≤ a ∧ b ≤ k.as
    · rw [triangleMap_app_of x c e h]
      rcases gap j.as with hj | hj | hj
      · rw [triangleMap_app_of_not x c e (fun h' => absurd (h'.2.trans hj) (not_le.2 hab)) hij,
          triangleMap_app_of x c e ⟨hj, h.2⟩]
        unfold triangleApp
        rw [indicatorMap_eComp_of_le e hac hj]
        conv_rhs => rw [← sHomComp_assoc, sHomComp_constSimplex, ← x.map_comp]
        rfl
      · rw [triangleMap_app_of_not x c e
            (fun h' => absurd (hj ▸ h'.2 : b ≤ c) (not_le.2 hcb)) hij,
          triangleMap_app_of_not x c e
            (fun h' => absurd (hj ▸ h'.1 : c ≤ a) (not_le.2 hac)) hjk]
        unfold triangleApp
        rw [indicatorMap_app_of_forall_mem c e _ he d _ (fun l => by
          rw [eComp_app_obj_I]
          exact Or.inl (hj ▸ SimplicialThickening.Path.right _)),
          sHomComp_constSimplex, sHomComp_constSimplex, sHomComp_constSimplex,
          ← x.map_comp, ← x.map_comp, ← x.map_comp]
        rfl
      · rw [triangleMap_app_of x c e ⟨h.1, hj⟩,
          triangleMap_app_of_not x c e (fun h' => absurd (hj.trans h'.1) (not_le.2 hab)) hjk]
        unfold triangleApp
        rw [indicatorMap_eComp_of_ge e (hcb.le.trans hj)]
        conv_rhs => rw [sHomComp_assoc, sHomComp_assoc, sHomComp_constSimplex, ← x.map_comp]
        rfl
    · rw [triangleMap_app_of_not x c e h (hij.trans hjk),
        triangleMap_app_of_not x c e (fun h' => h ⟨h'.1, h'.2.trans hjk⟩) hij,
        triangleMap_app_of_not x c e (fun h' => h ⟨hij.trans h'.1, h'.2⟩) hjk,
        sHomComp_constSimplex, ← x.map_comp]
      rfl

variable (hac : a < c) (hcb : c < b) (gap : ∀ j : J, j ≤ a ∨ j = c ∨ b ≤ j)
  (he : (sHom (x.obj a) (x.obj b)).δ 0 e =
    homEquiv' _ _ (x.map (homOfLE (hac.le.trans hcb.le))))

/-- The value of the underlying functor of `triangleFunctor` at a path from `i` to `j`, unless
`i ≤ a` and `b ≤ j`: the map `i ≤ j`. -/
theorem underlying_triangleFunctor_map_of_not
    {i j : SimplicialThickening J} (h : ¬ (i.as ≤ a ∧ b ≤ j.as)) (p : i ⟶ j) :
    (underlying (triangleFunctor x e hac hcb gap he)).map p =
      x.map (homOfLE (SimplicialThickening.Path.le p)) := by
  rw [underlying_map]
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  change (triangleMap x c e i j).app (op ⦋0⦌) _ = _
  rw [triangleMap_app_of_not x c e h (SimplicialThickening.Path.le p), constSimplex_zero]
  rfl

/-- The value of the underlying functor of `triangleFunctor` at a path from `i ≤ a` to `j ≥ b`
that avoids `c`: the composite through the origin of the edge. -/
theorem underlying_triangleFunctor_map_of_not_mem
    {i j : SimplicialThickening J} (h : i.as ≤ a ∧ b ≤ j.as) (p : i ⟶ j) (hc : c ∉ p.I) :
    (underlying (triangleFunctor x e hac hcb gap he)).map p =
      x.map (homOfLE h.1) ≫ (homEquiv' _ _).symm ((sHom _ _).δ 1 e) ≫ x.map (homOfLE h.2) := by
  rw [underlying_map]
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  refine ((triangleMap_app_of x c e h _ _).trans (triangleApp_zero x c e h _)).trans ?_
  have key : (indicatorMap c e i j).app (op ⦋0⦌) (homEquiv' i j p) = (sHom _ _).δ 1 e := by
    change (sHom _ _).map (pathIndicator c (ComposableArrows.mk₀ p)).op e = _
    rw [pathIndicator_mk₀_of_not_mem p hc]
    rfl
  exact congrArg (fun s => homEquiv' _ _ (x.map (homOfLE h.1) ≫ (homEquiv' _ _).symm s ≫
    x.map (homOfLE h.2))) key

end Triangle

section TwoSimplex

variable {X Y Z : C}

/-- In the copy of `Fin 3` in the universe `v`, the element `1` is smaller than `2`. -/
theorem up_one_lt_two : (⟨1⟩ : ULift.{v} (Fin 3)) < ⟨2⟩ :=
  (by decide : (1 : Fin 3) < 2)

/-- Every element of the copy of `Fin 3` is at most `0`, equal to `1`, or at least `2`. -/
theorem up_le_zero_or_eq_one_or_two_le (j : ULift.{v} (Fin 3)) :
    j ≤ ⟨0⟩ ∨ j = ⟨1⟩ ∨ (⟨2⟩ : ULift.{v} (Fin 3)) ≤ j := by
  obtain ⟨j⟩ := j
  have : j ≤ 0 ∨ j = 1 ∨ 2 ≤ j := by omega
  rcases this with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (congrArg ULift.up h))
  · exact Or.inr (Or.inr h)

/-- The chain `X ⟶ Y ⟶ Z` of two composable maps, indexed by the copy of `Fin 3` in the
universe of the maps. -/
noncomputable def triangleChain (f : X ⟶ Y) (g : Y ⟶ Z) : ULift.{v} (Fin 3) ⥤ C :=
  down.{v} 2 ⋙ ComposableArrows.mk₂ f g

/-- The 2-simplex of the coherent nerve of `C` defined by maps `f : X ⟶ Y` and `g : Y ⟶ Z` and
an edge `e` of the mapping object from `X` to `Z` whose end is the composite `f ≫ g`: its
vertices are `X`, `Y`, `Z`, its faces opposite to the vertices `2` and `0` are the edges of `f`
and `g`, its face opposite to `1` is the edge of the origin of `e`, and `e` is the homotopy from
that origin to `f ≫ g`.

See more: lurie-htt p.41 ; lurie-htt p.40 -/
noncomputable def triangle (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C :=
  triangleFunctor (triangleChain f g) (a := ⟨0⟩) (c := ⟨1⟩) (b := ⟨2⟩) e up_zero_lt_one.{v}
    up_one_lt_two.{v} up_le_zero_or_eq_one_or_two_le.{v} he

end TwoSimplex

end CoherentNerve
