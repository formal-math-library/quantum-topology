/-
Components of the simplices over the one-point set of an operadic nerve.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Members
import Canon.Lemmas.PrOperad.CellMap.Comap

/-!
# Simplices of one-member families

* `IsUnarySimplex`: a simplicial functor to families of objects all of whose families have one
  member and none of whose morphisms discards it.
* `pathComponent`, `pathComponentClass`: the morphisms and classes of paths of the members, with
  their functoriality and compatibility with composition and with monotone maps.
* `triangleClass`, `triangleClass_cocycle`: the class of a triangle and its equation for four
  vertices.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open OperadicNerve OrderData

universe u

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {J : Type u} [LinearOrder J]

/-- All families of a simplicial functor have one member and no morphism discards it. -/
structure IsUnarySimplex
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U hC)) : Prop where
  card : ∀ i, (S.obj i).1 = 1
  isKept_edge : ∀ {i j : J} (h : i ≤ j), IsKept (pointHom S (CoherentNerve.edgePath i j h))

namespace IsUnarySimplex

variable {S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U hC)}
  (hS : IsUnarySimplex S)

include hS in
/-- No morphism of a path discards the member. -/
theorem isKept {i j : SimplicialThickening J} (p : i ⟶ j) : IsKept (pointHom S p) := by
  have h : i.as ≤ j.as := SimplicialThickening.Path.le p
  have hsub : (CoherentNerve.edgePath i.as j.as h).I ⊆ p.I := by
    rintro t (rfl | rfl)
    exacts [p.left, p.right]
  obtain ⟨γ, -⟩ := Quotient.exists_rep (thickClass S (pathHom hsub))
  have := isKept_path (hS.isKept_edge h) γ 1
  rwa [γ.target] at this

/-- The member at a vertex. -/
abbrev vertexMember (i : SimplicialThickening J) : C :=
  member (S.obj i) (hS.card i)

/-- The morphism of members of a path. -/
def pathComponent {i j : SimplicialThickening J} (p : i ⟶ j) :
    hS.vertexMember i ⟶ hS.vertexMember j :=
  component (hS.card i) (hS.card j) (pointHom S p) (hS.isKept p)

theorem pathComponent_id (i : SimplicialThickening J) :
    hS.pathComponent (𝟙 i) = 𝟙 (hS.vertexMember i) :=
  (component_congr _ _ ((CoherentNerve.underlying S).map_id i) _ (isKept_id _)).trans
    (component_id _)

theorem pathComponent_comp {i j l : SimplicialThickening J} (p : i ⟶ j) (q : j ⟶ l) :
    hS.pathComponent (p ≫ q) = hS.pathComponent p ≫ hS.pathComponent q :=
  (component_congr _ _ (pointHom_comp S p q) _
    (isKept_comp (hS.isKept p) (hS.isKept q))).trans (component_comp _ _ _ _ _ _ _)

/-- The class of paths of members of an inclusion of paths. -/
def pathComponentClass {i j : SimplicialThickening J} {p q : i ⟶ j} (v : p ⟶ q) :
    Path.Homotopic.Quotient (hS.pathComponent p) (hS.pathComponent q) :=
  componentClass (hS.card i) (hS.card j) (hS.isKept p) (hS.isKept q) (thickClass S v)

theorem pathComponentClass_id {i j : SimplicialThickening J} (p : i ⟶ j) :
    hS.pathComponentClass (𝟙 p) = .refl _ := by
  rw [pathComponentClass, thickClass_id, componentClass_refl]
  rfl

theorem pathComponentClass_trans {i j : SimplicialThickening J} {p q r : i ⟶ j} (v : p ⟶ q)
    (v' : q ⟶ r) : hS.pathComponentClass (v ≫ v') =
      (hS.pathComponentClass v).trans (hS.pathComponentClass v') := by
  rw [pathComponentClass, thickClass_trans,
    componentClass_trans _ _ (hS.isKept p) (hS.isKept q) (hS.isKept r)]
  rfl

theorem pathComponentClass_congr {i j : SimplicialThickening J} {p p' q q' : i ⟶ j}
    (hp : p = p') (hq : q = q') (v : p ⟶ q) (v' : p' ⟶ q') :
    hS.pathComponentClass v = (hS.pathComponentClass v').cast
      (congrArg hS.pathComponent hp) (congrArg hS.pathComponent hq) := by
  subst hp hq
  rw [subsingleton_pathHom v v', Path.Homotopic.Quotient.cast_rfl_rfl]

theorem pathComponentClass_comp {i j l : SimplicialThickening J} {p p' : i ⟶ j} {q q' : j ⟶ l}
    (v : p ⟶ p') (v' : q ⟶ q') :
    hS.pathComponentClass (compHom v v') =
      (homClassComp hC (hS.pathComponentClass v) (hS.pathComponentClass v')).cast
        (hS.pathComponent_comp p q) (hS.pathComponent_comp p' q') := by
  rw [pathComponentClass, thickClass_comp S v v' (compHom v v'),
    componentClass_cast _ _ (isKept_comp (hS.isKept p) (hS.isKept q))
      (isKept_comp (hS.isKept p') (hS.isKept q')),
    componentClass_classComp _ (hS.card j) _ (hS.isKept p) (hS.isKept p') (hS.isKept q)
      (hS.isKept q'), Path.Homotopic.Quotient.cast_cast]
  rfl

/-- The morphism of members of a pair of vertices. -/
abbrev edgeComponent {i j : J} (h : i ≤ j) : hS.vertexMember ⟨i⟩ ⟶ hS.vertexMember ⟨j⟩ :=
  hS.pathComponent (CoherentNerve.edgePath i j h)

theorem edgeComponent_refl (i : J) : hS.edgeComponent (le_refl i) = 𝟙 (hS.vertexMember ⟨i⟩) :=
  (congrArg hS.pathComponent (CoherentNerve.edgePath_self i _)).trans (hS.pathComponent_id _)

/-- The class of paths of a triangle. -/
def triangleClass {i j l : J} (h : i ≤ j) (h' : j ≤ l) :
    Path.Homotopic.Quotient (hS.edgeComponent (h.trans h'))
      (hS.edgeComponent h ≫ hS.edgeComponent h') :=
  (hS.pathComponentClass (pathHom (edgePath_subset_comp h h'))).cast rfl
    (hS.pathComponent_comp _ _).symm

theorem triangleClass_of_eq {i j l : J} (h : i ≤ j) (h' : j ≤ l)
    (e : CoherentNerve.edgePath i l (h.trans h') =
      CoherentNerve.edgePath i j h ≫ CoherentNerve.edgePath j l h')
    (e' : hS.edgeComponent (h.trans h') = hS.edgeComponent h ≫ hS.edgeComponent h') :
    hS.triangleClass h h' = (Path.Homotopic.Quotient.refl _).cast e' rfl := by
  rw [triangleClass, hS.pathComponentClass_congr e rfl _ (𝟙 _), pathComponentClass_id,
    Path.Homotopic.Quotient.cast_cast]
  exact refl_cast (hS.pathComponent_comp _ _).symm e' rfl
where
  refl_cast {X : Type u} [TopologicalSpace X] {a a' b : X} {ha : a' = a} (hb : b = a)
      (hb' : a' = b) (hb'' : b = b) :
      (Path.Homotopic.Quotient.refl a).cast ha hb =
        (Path.Homotopic.Quotient.refl b).cast hb' hb'' := by
    subst ha hb
    rfl

/-- The classes of the triangles satisfy the equation of four vertices. -/
theorem triangleClass_cocycle {i j l m : J} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m) :
    (hS.triangleClass (h₁.trans h₂) h₃).trans
        (homClassComp hC (hS.triangleClass h₁ h₂) (.refl (hS.edgeComponent h₃))) =
      ((hS.triangleClass h₁ (h₂.trans h₃)).trans
        (homClassComp hC (.refl (hS.edgeComponent h₁)) (hS.triangleClass h₂ h₃))).cast rfl
          (Category.assoc _ _ _) := by
  have hl : hS.pathComponentClass (pathHom (edgePath_subset_comp (h₁.trans h₂) h₃) ≫
      compHom (pathHom (edgePath_subset_comp h₁ h₂)) (𝟙 (CoherentNerve.edgePath l m h₃))) = _ :=
    hS.pathComponentClass_congr rfl (Category.assoc _ _ _) _
      (pathHom (edgePath_subset_comp h₁ (h₂.trans h₃)) ≫
        compHom (𝟙 (CoherentNerve.edgePath i j h₁)) (pathHom (edgePath_subset_comp h₂ h₃)))
  rw [pathComponentClass_trans, pathComponentClass_trans, pathComponentClass_comp,
    pathComponentClass_comp, pathComponentClass_id, pathComponentClass_id] at hl
  exact cast_cocycle hC (e₃ := hS.pathComponent_comp _ _) (e₀ := hS.pathComponent_comp _ _) hl
where
  cast_cocycle (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
      {A B D E : C} {f : A ⟶ B} {g : B ⟶ D} {r : D ⟶ E} {fg fg' : A ⟶ D} {gr gr' : B ⟶ E}
      {efr efr' efg efg' : A ⟶ E} {e : A ⟶ E}
      {c₁ : Path.Homotopic.Quotient e efr} {c₂ : Path.Homotopic.Quotient e efg}
      {c₃ : Path.Homotopic.Quotient fg fg'} {c₀ : Path.Homotopic.Quotient gr gr'}
      {e₁ : efr = fg ≫ r} {e₁' : efr' = fg' ≫ r} {e₂ : efg = f ≫ gr} {e₂' : efg' = f ≫ gr'}
      {e₃ : fg' = f ≫ g} {e₀ : gr' = g ≫ r} {q : efr' = efg'}
      (hl : c₁.trans ((homClassComp hC c₃ (.refl r)).cast e₁ e₁') =
        (c₂.trans ((homClassComp hC (.refl f) c₀).cast e₂ e₂')).cast rfl q) :
      (c₁.cast rfl e₁.symm).trans (homClassComp hC (c₃.cast rfl e₃.symm) (.refl r)) =
        ((c₂.cast rfl e₂.symm).trans (homClassComp hC (.refl f) (c₀.cast rfl e₀.symm))).cast rfl
          (Category.assoc f g r) := by
    subst e₀ e₃ e₁ e₁' e₂ e₂'
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hl ⊢
    exact hl

/-! ### Monotone maps -/

variable {J' : Type u} [LinearOrder J'] (f : J' →o J)

include hS in
theorem comap : IsUnarySimplex ((SimplicialThickening.functor f).comp SSet S) where
  card i := hS.card ⟨f i.as⟩
  isKept_edge {i j} h := by
    rw [pointHom_comp_functor]
    exact hS.isKept _

theorem pathComponent_comap {i j : SimplicialThickening J'} (p : i ⟶ j) :
    (hS.comap f).pathComponent p =
      hS.pathComponent ((SimplicialThickening.functorMap f i j).obj p) :=
  component_congr _ _ (pointHom_comp_functor S f p) _ _

theorem pathComponentClass_comap {i j : SimplicialThickening J'} {p q : i ⟶ j} (v : p ⟶ q) :
    (hS.comap f).pathComponentClass v =
      (hS.pathComponentClass ((SimplicialThickening.functorMap f i j).map v)).cast
        (hS.pathComponent_comap f p) (hS.pathComponent_comap f q) := by
  rw [pathComponentClass, thickClass_comp_functor]
  exact componentClass_cast _ _ (hS.isKept _) (hS.isKept _) _ _ _ _ _

theorem functorMap_edgePath (f : J' →o J) {a b : J'} (h : a ≤ b) :
    (SimplicialThickening.functorMap f ⟨a⟩ ⟨b⟩).obj (CoherentNerve.edgePath a b h) =
      CoherentNerve.edgePath (f a) (f b) (f.monotone h) :=
  SimplicialThickening.Path.ext (Set.image_pair _ _ _)

theorem functorMap_edgePath_comp (f : J' →o J) {a b c : J'} (hab : a ≤ b) (hbc : b ≤ c) :
    (SimplicialThickening.functorMap f ⟨a⟩ ⟨c⟩).obj
        (CoherentNerve.edgePath a b hab ≫ CoherentNerve.edgePath b c hbc) =
      CoherentNerve.edgePath (f a) (f b) (f.monotone hab) ≫
        CoherentNerve.edgePath (f b) (f c) (f.monotone hbc) :=
  SimplicialThickening.Path.ext (by
    change f '' ({a, b} ∪ {b, c}) = {f a, f b} ∪ {f b, f c}
    rw [Set.image_union, Set.image_pair, Set.image_pair])

theorem edgeComponent_comap {i j : J'} (h : i ≤ j) :
    (hS.comap f).edgeComponent h = hS.edgeComponent (f.monotone h) :=
  (hS.pathComponent_comap f _).trans
    (congrArg hS.pathComponent (functorMap_edgePath f h))

theorem triangleClass_comap {i j l : J'} (h : i ≤ j) (h' : j ≤ l) :
    (hS.comap f).triangleClass h h' =
      (hS.triangleClass (f.monotone h) (f.monotone h')).cast
        (hS.edgeComponent_comap f (h.trans h'))
        (congrArg₂ (· ≫ ·) (hS.edgeComponent_comap f h) (hS.edgeComponent_comap f h')) := by
  unfold triangleClass
  rw [hS.pathComponentClass_comap f,
    hS.pathComponentClass_congr (functorMap_edgePath f (h.trans h'))
      (functorMap_edgePath_comp f h h') _ (pathHom (edgePath_subset_comp _ _))]
  exact (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
    ((Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
      (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).symm)

end IsUnarySimplex

end FactorizationHomology.Bridge

end
