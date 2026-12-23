/-
Diagrams of the shape of a simplex in a bicategory, and their extension from subcomplexes.
-/
import Canon.Lemmas.Links3.HigherCategory.DuskinNerve

/-!
# Simplices of the Duskin nerve

A simplex of the Duskin nerve of a bicategory is given by its vertices, its edges and its
triangles, subject to the units and to one equation for every four distinct vertices.  So a
diagram on a subcomplex of a simplex that contains all edges extends to the simplex as soon as
there are 2-cells on the remaining triangles that satisfy the remaining equations.

* `ComparisonTheorems.TCPresentation.SimplexData`: the data of a simplex, with
  `SimplexData.toDiagram`.
* `ComparisonTheorems.TCPresentation.comap_extensionData`: extension from a subcomplex that
  contains all edges.
-/

open CategoryTheory Simplicial SSet Bicategory Opposite Published2.DuskinNerve stdSimplex

universe u v w w'

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B]

/-- The data of an `n`-simplex of the Duskin nerve. -/
structure SimplexData (n : ℕ) (B : Type v) [Bicategory.{w, w'} B] where
  /-- The object at a vertex. -/
  obj : Fin (n + 1) → B
  /-- The 1-cell on an edge. -/
  map {i j : Fin (n + 1)} (h : i ≤ j) : obj i ⟶ obj j
  /-- The 2-cell on a triangle. -/
  comp {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) : map h ≫ map h' ≅ map (h.trans h')
  map_refl (i : Fin (n + 1)) : map (le_refl i) = 𝟙 (obj i)
  comp_refl_left {i j : Fin (n + 1)} (h : i ≤ j) :
    (comp (le_refl i) h).hom = eqToHom (by rw [map_refl]) ≫ (λ_ (map h)).hom
  comp_refl_right {i j : Fin (n + 1)} (h : i ≤ j) :
    (comp h (le_refl j)).hom = eqToHom (by rw [map_refl]) ≫ (ρ_ (map h)).hom
  /-- The equation of four distinct vertices. -/
  assoc {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m) (_ : i < j) (_ : j < l)
    (_ : l < m) :
    (comp h₁ h₂).hom ▷ map h₃ ≫ (comp (h₁.trans h₂) h₃).hom =
      (α_ (map h₁) (map h₂) (map h₃)).hom ≫ map h₁ ◁ (comp h₂ h₃).hom ≫
        (comp h₁ (h₂.trans h₃)).hom

namespace SimplexData

/-- The equation of a tetrahedron that is degenerate at its first edge. -/
theorem assoc_left {a b c : B} {i : a ⟶ a} (hi : i = 𝟙 a) {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    (θ : f ≫ g ≅ h) {α : i ≫ f ≅ f} {β : i ≫ h ≅ h}
    (hα : α.hom = eqToHom (by rw [hi]) ≫ (λ_ f).hom)
    (hβ : β.hom = eqToHom (by rw [hi]) ≫ (λ_ h).hom) :
    α.hom ▷ g ≫ θ.hom = (α_ i f g).hom ≫ i ◁ θ.hom ≫ β.hom := by
  subst hi
  simp only [eqToHom_refl, Category.id_comp] at hα hβ
  rw [hα, hβ, leftUnitor_naturality]
  simp

/-- The equation of a tetrahedron that is degenerate at its second edge. -/
theorem assoc_middle {a b c : B} {i : b ⟶ b} (hi : i = 𝟙 b) {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    (θ : f ≫ g ≅ h) {α : f ≫ i ≅ f} {β : i ≫ g ≅ g}
    (hα : α.hom = eqToHom (by rw [hi]) ≫ (ρ_ f).hom)
    (hβ : β.hom = eqToHom (by rw [hi]) ≫ (λ_ g).hom) :
    α.hom ▷ g ≫ θ.hom = (α_ f i g).hom ≫ f ◁ β.hom ≫ θ.hom := by
  subst hi
  simp only [eqToHom_refl, Category.id_comp] at hα hβ
  rw [hα, hβ]
  simp

/-- The equation of a tetrahedron that is degenerate at its third edge. -/
theorem assoc_right {a b c : B} {i : c ⟶ c} (hi : i = 𝟙 c) {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    (θ : f ≫ g ≅ h) {α : h ≫ i ≅ h} {β : g ≫ i ≅ g}
    (hα : α.hom = eqToHom (by rw [hi]) ≫ (ρ_ h).hom)
    (hβ : β.hom = eqToHom (by rw [hi]) ≫ (ρ_ g).hom) :
    θ.hom ▷ i ≫ α.hom = (α_ f g i).hom ≫ f ◁ β.hom ≫ θ.hom := by
  subst hi
  simp only [eqToHom_refl, Category.id_comp] at hα hβ
  rw [hα, hβ, rightUnitor_naturality]
  simp

variable {n : ℕ} (D : SimplexData n B)

/-- The equation of four vertices. -/
theorem assoc' {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m) :
    (D.comp h₁ h₂).hom ▷ D.map h₃ ≫ (D.comp (h₁.trans h₂) h₃).hom =
      (α_ (D.map h₁) (D.map h₂) (D.map h₃)).hom ≫ D.map h₁ ◁ (D.comp h₂ h₃).hom ≫
        (D.comp h₁ (h₂.trans h₃)).hom := by
  rcases h₁.eq_or_lt with rfl | h₁'
  · exact assoc_left (D.map_refl i) (D.comp h₂ h₃) (D.comp_refl_left h₂)
      (D.comp_refl_left (h₂.trans h₃))
  rcases h₂.eq_or_lt with rfl | h₂'
  · exact assoc_middle (D.map_refl j) (D.comp h₁ h₃) (D.comp_refl_right h₁) (D.comp_refl_left h₃)
  rcases h₃.eq_or_lt with rfl | h₃'
  · exact assoc_right (D.map_refl l) (D.comp h₁ h₂) (D.comp_refl_right (h₁.trans h₂))
      (D.comp_refl_right h₂)
  exact D.assoc h₁ h₂ h₃ h₁' h₂' h₃'

/-- The diagram of the data of a simplex. -/
def toDiagram : Diagram (Δ[n] : SSet.{u}) B where
  obj x := D.obj (x 0)
  map e := D.map (le_of_edge e)
  comp {_ _ _ e f _} _ := D.comp (le_of_edge e) (le_of_edge f)
  map_id x := D.map_refl (x 0)
  comp_idComp e := D.comp_refl_left (le_of_edge e)
  comp_compId e := D.comp_refl_right (le_of_edge e)
  comp_assoc {_ _ _ _ ab bc cd _ _ _} _ _ _ _ _ _ _ _ _ :=
    D.assoc' (le_of_edge ab) (le_of_edge bc) (le_of_edge cd)

end SimplexData

section Subcomplex

variable {n : ℕ} (A : (Δ[n] : SSet.{u}).Subcomplex)

/-- A subcomplex of a simplex contains all edges. -/
def ContainsEdges : Prop :=
  ∀ s : (Δ[n] : SSet.{u}) _⦋1⦌, s ∈ A.obj (op ⦋1⦌)

variable {A} (hA : ContainsEdges A)

include hA in
/-- A subcomplex that contains all edges contains all vertices. -/
theorem ContainsEdges.mem (s : (Δ[n] : SSet.{u}) _⦋0⦌) : s ∈ A.obj (op ⦋0⦌) := by
  have h := A.map (SimplexCategory.δ (n := 0) 0).op (hA ((Δ[n] : SSet.{u}).σ 0 s))
  have e : (Δ[n] : SSet.{u}).map (SimplexCategory.δ (n := 0) 0).op ((Δ[n] : SSet.{u}).σ 0 s) = s :=
    (Δ[n] : SSet.{u}).δ_comp_σ_self_apply (i := 0) s
  exact e ▸ h

/-- A vertex of a subcomplex. -/
def subPt (i : Fin (n + 1)) : (A : SSet.{u}) _⦋0⦌ :=
  ⟨obj₀Equiv.symm i, hA.mem _⟩

/-- An edge of a subcomplex. -/
def subEdge {i j : Fin (n + 1)} (h : i ≤ j) : Edge (subPt hA i) (subPt hA j) :=
  .mk (⟨(stdEdge h).edge, hA _⟩ : (A : SSet.{u}) _⦋1⦌) (Subtype.ext (stdEdge h).src_eq)
    (Subtype.ext (stdEdge h).tgt_eq)

/-- A triangle of a subcomplex. -/
def subTriangle {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l)
    (ht : (stdTriangle.{u} h h').simplex ∈ A.obj (op ⦋2⦌)) :
    Edge.CompStruct (subEdge hA h) (subEdge hA h') (subEdge hA (h.trans h')) :=
  .mk (⟨(stdTriangle h h').simplex, ht⟩ : (A : SSet.{u}) _⦋2⦌) (Subtype.ext (stdTriangle h h').d₂)
    (Subtype.ext (stdTriangle h h').d₀) (Subtype.ext (stdTriangle h h').d₁)

/-- The tetrahedron with four given vertices. -/
def stdTetrahedron {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m) :
    (Δ[n] : SSet.{u}) _⦋3⦌ :=
  objEquiv.symm (SimplexCategory.mkHom ⟨![i, j, l, m], by
    refine Fin.monotone_iff_le_succ.2 fun a => ?_
    fin_cases a
    · exact h₁
    · exact h₂
    · exact h₃⟩)

section Extension

variable (V : Diagram (A : SSet.{u}) B)

/-- The equation of a tetrahedron with given 2-cells on its four faces. -/
def IsTetrahedron {a b c d : B} {ab : a ⟶ b} {bc : b ⟶ c} {cd : c ⟶ d} {ac : a ⟶ c} {bd : b ⟶ d}
    {ad : a ⟶ d} (t₃ : ab ≫ bc ≅ ac) (t₁ : ac ≫ cd ≅ ad) (t₀ : bc ≫ cd ≅ bd)
    (t₂ : ab ≫ bd ≅ ad) : Prop :=
  t₃.hom ▷ cd ≫ t₁.hom = (α_ ab bc cd).hom ≫ ab ◁ t₀.hom ≫ t₂.hom

include hA in
/-- A triangle that is degenerate at its first edge lies in a subcomplex that contains all
edges. -/
theorem ContainsEdges.mem_idComp {i j : Fin (n + 1)} (h : i ≤ j) :
    (stdTriangle.{u} (le_refl i) h).simplex ∈ A.obj (op ⦋2⦌) := by
  have e : (stdTriangle.{u} (le_refl i) h).simplex =
      (Δ[n] : SSet.{u}).map (SimplexCategory.σ (n := 1) 0).op (stdEdge h).edge :=
    stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl
  exact e ▸ A.map (SimplexCategory.σ (n := 1) 0).op (hA (stdEdge h).edge)

include hA in
/-- A triangle that is degenerate at its second edge lies in a subcomplex that contains all
edges. -/
theorem ContainsEdges.mem_compId {i j : Fin (n + 1)} (h : i ≤ j) :
    (stdTriangle.{u} h (le_refl j)).simplex ∈ A.obj (op ⦋2⦌) := by
  have e : (stdTriangle.{u} h (le_refl j)).simplex =
      (Δ[n] : SSet.{u}).map (SimplexCategory.σ (n := 1) 1).op (stdEdge h).edge :=
    stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl
  exact e ▸ A.map (SimplexCategory.σ (n := 1) 1).op (hA (stdEdge h).edge)

/-- The 1-cell on a degenerate edge of a subcomplex is an identity. -/
theorem map_subEdge_refl (i : Fin (n + 1)) : V.map (subEdge hA (le_refl i)) = 𝟙 _ := by
  have : subEdge hA (le_refl i) = .id (subPt hA i) :=
    Edge.ext (Subtype.ext (congrArg Edge.edge (stdEdge_refl i)))
  rw [this, V.map_id]

variable (θ : ∀ {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l),
  V.map (subEdge hA h) ≫ V.map (subEdge hA h') ≅ V.map (subEdge hA (h.trans h')))
  (hθ : ∀ {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) ht,
    θ h h' = V.comp (subTriangle hA h h' ht))
  (hassoc : ∀ {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m), i < j → j < l →
    l < m → stdTetrahedron.{u} h₁ h₂ h₃ ∉ A.obj (op ⦋3⦌) →
      IsTetrahedron (θ h₁ h₂) (θ (h₁.trans h₂) h₃) (θ h₂ h₃) (θ h₁ (h₂.trans h₃)))

omit hθ hassoc in
/-- The faces of a tetrahedron of a subcomplex lie in it. -/
theorem stdTriangle_mem_of_stdTetrahedron_mem {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l)
    (h₃ : l ≤ m) (hs : stdTetrahedron.{u} h₁ h₂ h₃ ∈ A.obj (op ⦋3⦌)) :
    (stdTriangle.{u} h₁ h₂).simplex ∈ A.obj (op ⦋2⦌) ∧
      (stdTriangle.{u} (h₁.trans h₂) h₃).simplex ∈ A.obj (op ⦋2⦌) ∧
      (stdTriangle.{u} h₂ h₃).simplex ∈ A.obj (op ⦋2⦌) ∧
      (stdTriangle.{u} h₁ (h₂.trans h₃)).simplex ∈ A.obj (op ⦋2⦌) := by
  have face : ∀ {a b c : Fin (n + 1)} (p : a ≤ b) (p' : b ≤ c) (q : Fin 4),
      (Δ[n] : SSet.{u}).δ q (stdTetrahedron h₁ h₂ h₃) = (stdTriangle p p').simplex →
      (stdTriangle.{u} p p').simplex ∈ A.obj (op ⦋2⦌) :=
    fun p p' q hq => hq ▸ A.map (SimplexCategory.δ q).op hs
  exact ⟨face _ _ 3 (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl),
    face _ _ 1 (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl),
    face _ _ 0 (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl),
    face _ _ 2 (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)⟩

omit hθ hassoc in
/-- The equation of a tetrahedron of a subcomplex. -/
theorem isTetrahedron_comp {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m)
    (hs : stdTetrahedron.{u} h₁ h₂ h₃ ∈ A.obj (op ⦋3⦌)) (t₃ t₁ t₀ t₂) :
    IsTetrahedron (V.comp (subTriangle hA h₁ h₂ t₃))
      (V.comp (subTriangle hA (h₁.trans h₂) h₃ t₁)) (V.comp (subTriangle hA h₂ h₃ t₀))
      (V.comp (subTriangle hA h₁ (h₂.trans h₃) t₂)) :=
  V.comp_assoc _ _ _ _ (⟨stdTetrahedron h₁ h₂ h₃, hs⟩ : (A : SSet.{u}) _⦋3⦌)
    (Subtype.ext (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl))
    (Subtype.ext (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl))
    (Subtype.ext (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl))
    (Subtype.ext (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl))

include hθ hassoc in
/-- The equation of any four vertices. -/
theorem isTetrahedron_of_extension {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m)
    (h₁' : i < j) (h₂' : j < l) (h₃' : l < m) :
    IsTetrahedron (θ h₁ h₂) (θ (h₁.trans h₂) h₃) (θ h₂ h₃) (θ h₁ (h₂.trans h₃)) := by
  by_cases hs : stdTetrahedron.{u} h₁ h₂ h₃ ∈ A.obj (op ⦋3⦌)
  · obtain ⟨t₃, t₁, t₀, t₂⟩ := stdTriangle_mem_of_stdTetrahedron_mem h₁ h₂ h₃ hs
    rw [hθ _ _ t₃, hθ _ _ t₁, hθ _ _ t₀, hθ _ _ t₂]
    exact isTetrahedron_comp hA V h₁ h₂ h₃ hs _ _ _ _
  · exact hassoc h₁ h₂ h₃ h₁' h₂' h₃' hs

/-- The data of a simplex that extend a diagram on a subcomplex. -/
def extensionData : SimplexData n B where
  obj i := V.obj (subPt hA i)
  map h := V.map (subEdge hA h)
  comp h h' := θ h h'
  map_refl i := map_subEdge_refl hA V i
  comp_refl_left {i j} h := by
    rw [hθ (le_refl i) h (hA.mem_idComp h)]
    refine V.comp_of_eq_idComp _ ?_ ?_ _
    · exact Edge.ext (Subtype.ext (congrArg Edge.edge (stdEdge_refl i)))
    · exact Subtype.ext (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
  comp_refl_right {i j} h := by
    rw [hθ h (le_refl j) (hA.mem_compId h)]
    refine V.comp_of_eq_compId _ ?_ ?_ _
    · exact Edge.ext (Subtype.ext (congrArg Edge.edge (stdEdge_refl j)))
    · exact Subtype.ext (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
  assoc h₁ h₂ h₃ h₁' h₂' h₃' :=
    isTetrahedron_of_extension hA V θ hθ hassoc h₁ h₂ h₃ h₁' h₂' h₃'

/-- A diagram on a subcomplex that contains all edges extends to the simplex along 2-cells on all
triangles. -/
theorem comap_extensionData :
    (extensionData hA V θ hθ hassoc).toDiagram.comap A.ι = V := by
  have pt : ∀ x : (A : SSet.{u}) _⦋0⦌, subPt hA (x.1 0) = x := fun x =>
    Subtype.ext (obj₀Equiv.symm_apply_apply x.1)
  have ed : ∀ {x y : (A : SSet.{u}) _⦋0⦌} (e : Edge x y),
      (subEdge hA (le_of_edge (e.map A.ι))).edge = e.edge := fun e =>
    Subtype.ext (stdEdge_edge (e.map A.ι))
  refine Diagram.ext_heq (fun x => congrArg V.obj (pt x)) (fun e => V.map_heq (ed e)) ?_
  intro x y z e f g t
  have ht := stdTriangle_simplex (t.map A.ι)
  have ht' : (stdTriangle.{u} (le_of_edge (e.map A.ι)) (le_of_edge (f.map A.ι))).simplex ∈
      A.obj (op ⦋2⦌) := ht ▸ t.simplex.2
  exact (heq_of_eq (hθ _ _ ht')).trans (V.comp_heq (Subtype.ext ht))

section Fill

variable {a b c : Fin (n + 1)} {hab : a ≤ b} {hbc : b ≤ c}
  (τ : V.map (subEdge hA hab) ≫ V.map (subEdge hA hbc) ≅ V.map (subEdge hA (hab.trans hbc)))

/-- The given 2-cell at three vertices that are equal to the given ones. -/
def castComp {i j l : Fin (n + 1)} (hi : i = a) (hj : j = b) (hl : l = c) (h : i ≤ j) (h' : j ≤ l) :
    V.map (subEdge hA h) ≫ V.map (subEdge hA h') ≅ V.map (subEdge hA (h.trans h')) := by
  subst hi hj hl
  exact τ

variable (hm : ∀ {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l),
    (stdTriangle.{u} h h').simplex ∉ A.obj (op ⦋2⦌) → i = a ∧ j = b ∧ l = c)

open Classical in
/-- The 2-cells on all triangles given by a diagram on a subcomplex with at most one missing
triangle and by a 2-cell on this triangle. -/
noncomputable def fillComp {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) :
    V.map (subEdge hA h) ≫ V.map (subEdge hA h') ≅ V.map (subEdge hA (h.trans h')) :=
  if ht : (stdTriangle.{u} h h').simplex ∈ A.obj (op ⦋2⦌) then V.comp (subTriangle hA h h' ht)
  else castComp hA V τ (hm h h' ht).1 (hm h h' ht).2.1 (hm h h' ht).2.2 h h'

/-- On a triangle of the subcomplex the filled 2-cell is the one of the diagram. -/
theorem fillComp_of_mem {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l)
    (ht : (stdTriangle.{u} h h').simplex ∈ A.obj (op ⦋2⦌)) :
    fillComp hA V τ hm h h' = V.comp (subTriangle hA h h' ht) :=
  dif_pos ht

/-- On the missing triangle the filled 2-cell is the given one. -/
theorem fillComp_of_not_mem (ht : (stdTriangle.{u} hab hbc).simplex ∉ A.obj (op ⦋2⦌)) :
    fillComp hA V τ hm hab hbc = τ :=
  dif_neg ht

end Fill

end Extension

end Subcomplex

end ComparisonTheorems.TCPresentation
