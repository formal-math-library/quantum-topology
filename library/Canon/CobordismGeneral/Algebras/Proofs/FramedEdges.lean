import Canon.CobordismGeneral.Algebras.Proofs.ColumnArrows
import Mathlib.CategoryTheory.EqToHom

/-!
# Framed edges and the arrows of a column

An object of `S 1` whose vertices are identified with two objects of `S 0` gives, by lifting, one
arrow of the homotopy category of the column of `S`.  Isomorphisms compatible with the frames do
not change the arrow, maps of simplicial categories act on frames, an isomorphism of objects
gives the arrow of a framed degenerate edge, and framed objects of `S 2` give composites.

## Main definitions and results

* `CobordismGeneral.Algebras.FramedEdge`, `FramedEdge.Rel`, `FramedEdge.arrow`
* `CobordismGeneral.Algebras.FramedEdge.arrow_eq_of_rel`, `map_arrow`
* `CobordismGeneral.Algebras.FramedEdge.isComposite_sides`, `isComposite_const_left`
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismGeneral.Algebras

variable (S : SimplexCategoryᵒᵖ ⥤ Cat.{v, u})

/-- The degenerate edge on an object, as a functor. -/
abbrev degeneratePull : S.obj (op ⦋0⦌) ⥤ S.obj (op ⦋1⦌) :=
  (S.map (SimplexCategory.σ (0 : Fin 1)).op).toFunctor

/-- The vertices of a degenerate edge. -/
theorem degeneratePull_vertexPull (i : Fin 2) :
    degeneratePull S ⋙ vertexPull S 1 i = 𝟭 _ := by
  refine (pull_comp S _ _).trans ?_
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from
    Subsingleton.elim _ _, op_id, S.map_id]
  rfl

/-- Two identifications of equal objects before an isomorphism are one. -/
theorem eqToIso_eqToIso_hom {C : Type u} [Category.{v} C] {w x y z : C} (p : w = x) (q : x = y)
    (g : y ≅ z) : (eqToIso p ≪≫ eqToIso q ≪≫ g).hom = eqToHom (p.trans q) ≫ g.hom := by
  subst p q
  simp

/-- An object of `S 1` with identifications of its two vertices. -/
structure FramedEdge (a b : S.obj (op ⦋0⦌)) where
  /-- The object. -/
  obj : S.obj (op ⦋1⦌)
  /-- The identification of the first vertex. -/
  left : (vertexPull S 1 0).obj obj ≅ a
  /-- The identification of the last vertex. -/
  right : (vertexPull S 1 1).obj obj ≅ b

variable {S} {a b a' b' : S.obj (op ⦋0⦌)}

namespace FramedEdge

/-- A framed edge with other identifications of the vertices. -/
abbrev reframe (E : FramedEdge S a b) (α : a ≅ a') (β : b ≅ b') : FramedEdge S a' b' :=
  ⟨E.obj, E.left ≪≫ α, E.right ≪≫ β⟩

/-- Two framed edges are related when an isomorphism respects the frames. -/
def Rel (E E' : FramedEdge S a b) : Prop :=
  ∃ θ : E.obj ≅ E'.obj, (vertexPull S 1 0).map θ.hom ≫ E'.left.hom = E.left.hom ∧
    (vertexPull S 1 1).map θ.hom ≫ E'.right.hom = E.right.hom

theorem Rel.refl (E : FramedEdge S a b) : E.Rel E :=
  ⟨Iso.refl _, by simp, by simp⟩

theorem Rel.symm {E E' : FramedEdge S a b} (h : E.Rel E') : E'.Rel E := by
  obtain ⟨θ, h₀, h₁⟩ := h
  refine ⟨θ.symm, ?_, ?_⟩
  · rw [← h₀, Iso.symm_hom, ← Functor.map_comp_assoc]
    simp
  · rw [← h₁, Iso.symm_hom, ← Functor.map_comp_assoc]
    simp

theorem Rel.trans {E E' E'' : FramedEdge S a b} (h : E.Rel E') (h' : E'.Rel E'') : E.Rel E'' := by
  obtain ⟨θ, h₀, h₁⟩ := h
  obtain ⟨θ', h₀', h₁'⟩ := h'
  exact ⟨θ ≪≫ θ', by simp [h₀, h₀'], by simp [h₁, h₁']⟩

theorem Rel.reframe {E E' : FramedEdge S a b} (h : E.Rel E') (α : a ≅ a') (β : b ≅ b') :
    (E.reframe α β).Rel (E'.reframe α β) := by
  obtain ⟨θ, h₀, h₁⟩ := h
  exact ⟨θ, by simp [← h₀], by simp [← h₁]⟩

/-- An object with its vertices exactly the ends, as a framed edge. -/
abbrev strict (y : S.obj (op ⦋1⦌)) (h₀ : (vertexPull S 1 0).obj y = a)
    (h₁ : (vertexPull S 1 1).obj y = b) : FramedEdge S a b :=
  ⟨y, eqToIso h₀, eqToIso h₁⟩

/-- Every framed edge is related to one whose vertices are exactly the ends. -/
theorem exists_rel_strict (hS : LiftsVertices S 1) (E : FramedEdge S a b) :
    ∃ y h₀ h₁, E.Rel (strict y h₀ h₁) := by
  obtain ⟨y, e, h, he⟩ := hS E.obj ![a, b] (Fin.cases E.left (Fin.cases E.right fun i => i.elim0))
  refine ⟨y, h 0, h 1, e, ?_, ?_⟩
  · rw [he 0]
    change (E.left.hom ≫ eqToHom (h 0).symm) ≫ eqToHom (h 0) = E.left.hom
    exact (Category.assoc _ _ _).trans ((congrArg (E.left.hom ≫ ·)
      (eqToHom_trans _ _)).trans (Category.comp_id _))
  · rw [he 1]
    change (E.right.hom ≫ eqToHom (h 1).symm) ≫ eqToHom (h 1) = E.right.hom
    exact (Category.assoc _ _ _).trans ((congrArg (E.right.hom ≫ ·)
      (eqToHom_trans _ _)).trans (Category.comp_id _))

/-- The arrow of a framed edge. -/
def arrow (hS : LiftsVertices S 1) (E : FramedEdge S a b) : HoArrow (column S) :=
  columnArrow (E.exists_rel_strict hS).choose

variable (hS : LiftsVertices S 1)

/-- The arrow is that of every strict edge related to the framed one. -/
theorem arrow_eq_columnArrow {E : FramedEdge S a b} {y : S.obj (op ⦋1⦌)}
    {h₀ : (vertexPull S 1 0).obj y = a} {h₁ : (vertexPull S 1 1).obj y = b}
    (h : E.Rel (strict y h₀ h₁)) : E.arrow hS = columnArrow y := by
  obtain ⟨g₀, g₁, hg⟩ := (E.exists_rel_strict hS).choose_spec
  obtain ⟨θ, e₀, e₁⟩ := hg.symm.trans h
  refine (columnArrow_eq_iff hS).2 ⟨θ, fun i => ?_⟩
  fin_cases i
  · exact ⟨g₀.trans h₀.symm, by simpa [← cancel_mono (eqToHom h₀)] using e₀⟩
  · exact ⟨g₁.trans h₁.symm, by simpa [← cancel_mono (eqToHom h₁)] using e₁⟩

/-- Related framed edges have one arrow. -/
theorem arrow_eq_of_rel {E E' : FramedEdge S a b} (h : E.Rel E') : E.arrow hS = E'.arrow hS := by
  obtain ⟨y, h₀, h₁, hy⟩ := E'.exists_rel_strict hS
  rw [arrow_eq_columnArrow hS hy, arrow_eq_columnArrow hS (h.trans hy)]

/-- Frames changed by equalities give the same arrow. -/
theorem arrow_reframe_eqToIso (E : FramedEdge S a b) (ha : a = a') (hb : b = b') :
    (E.reframe (eqToIso ha) (eqToIso hb)).arrow hS = E.arrow hS := by
  subst ha hb
  exact arrow_eq_of_rel hS ⟨Iso.refl _, by simp, by simp⟩

/-- The source of the arrow. -/
theorem src_arrow (E : FramedEdge S a b) : (E.arrow hS).src = isoNervePoint a := by
  obtain ⟨y, h₀, h₁, hy⟩ := E.exists_rel_strict hS
  rw [arrow_eq_columnArrow hS hy, src_columnArrow, h₀]

/-- The target of the arrow. -/
theorem tgt_arrow (E : FramedEdge S a b) : (E.arrow hS).tgt = isoNervePoint b := by
  obtain ⟨y, h₀, h₁, hy⟩ := E.exists_rel_strict hS
  rw [arrow_eq_columnArrow hS hy, tgt_columnArrow, h₁]

/-! ### Maps of simplicial categories -/

section Map

variable {S' : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}} (η : S ⟶ S')

/-- Maps of simplicial categories commute with evaluation at a vertex. -/
theorem app_vertexPull (p : ℕ) (i : Fin (p + 1)) :
    (η.app (op ⦋p⦌)).toFunctor ⋙ vertexPull S' p i =
      vertexPull S p i ⋙ (η.app (op ⦋0⦌)).toFunctor :=
  (congrArg Cat.Hom.toFunctor (η.naturality _)).symm

/-- The image of a framed edge under a map of simplicial categories. -/
def map (E : FramedEdge S a b) :
    FramedEdge S' ((η.app (op ⦋0⦌)).toFunctor.obj a) ((η.app (op ⦋0⦌)).toFunctor.obj b) :=
  ⟨(η.app (op ⦋1⦌)).toFunctor.obj E.obj,
    eqToIso (Functor.congr_obj (app_vertexPull η 1 0) E.obj) ≪≫
      (η.app (op ⦋0⦌)).toFunctor.mapIso E.left,
    eqToIso (Functor.congr_obj (app_vertexPull η 1 1) E.obj) ≪≫
      (η.app (op ⦋0⦌)).toFunctor.mapIso E.right⟩

/-- Images of related edges are related. -/
theorem Rel.map {E E' : FramedEdge S a b} (h : E.Rel E') : (E.map η).Rel (E'.map η) := by
  obtain ⟨θ, h₀, h₁⟩ := h
  refine ⟨(η.app (op ⦋1⦌)).toFunctor.mapIso θ, ?_, ?_⟩
  · have e := Functor.congr_hom (app_vertexPull η 1 0) θ.hom
    simp only [Functor.comp_map] at e
    simp [FramedEdge.map, e, ← h₀]
  · have e := Functor.congr_hom (app_vertexPull η 1 1) θ.hom
    simp only [Functor.comp_map] at e
    simp [FramedEdge.map, e, ← h₁]

/-- The arrow of an image is the image of the arrow. -/
theorem map_arrow (hS' : LiftsVertices S' 1) (E : FramedEdge S a b) :
    HoArrow.map (Functor.whiskerRight η (isoNerveFunctor ⋙ (evaluation _ _).obj (op ⦋0⦌)))
      (E.arrow hS) = (E.map η).arrow hS' := by
  obtain ⟨y, h₀, h₁, hy⟩ := E.exists_rel_strict hS
  rw [arrow_eq_columnArrow hS hy, map_columnArrow η y]
  refine (arrow_eq_columnArrow hS' (h₀ := (Functor.congr_obj (app_vertexPull η 1 0) y).trans
    (congrArg (η.app _).toFunctor.obj h₀)) (h₁ := (Functor.congr_obj (app_vertexPull η 1 1) y).trans
    (congrArg (η.app _).toFunctor.obj h₁)) ((hy.map η).trans ⟨Iso.refl _, ?_, ?_⟩)).symm
  all_goals simp [FramedEdge.map, eqToHom_map]

end Map

/-! ### Isomorphisms of objects -/

/-- The framed degenerate edge of an isomorphism of objects. -/
def const (φ : a ≅ b) : FramedEdge S a b :=
  ⟨(degeneratePull S).obj a, eqToIso (Functor.congr_obj (degeneratePull_vertexPull S 0) a),
    eqToIso (Functor.congr_obj (degeneratePull_vertexPull S 1) a) ≪≫ φ⟩

/-- The identity arrow is that of the degenerate edge. -/
theorem arrow_const_refl :
    (const (Iso.refl a)).arrow hS = HoArrow.id (X := column S) (isoNervePoint a) :=
  (arrow_eq_columnArrow hS (E := const (Iso.refl a))
    (h₀ := Functor.congr_obj (degeneratePull_vertexPull S 0) a)
    (h₁ := Functor.congr_obj (degeneratePull_vertexPull S 1) a)
    ⟨Iso.refl _, by simp [const], by simp [const]⟩).trans (id_eq_columnArrow a).symm

/-- Reframing a degenerate edge conjugates its isomorphism. -/
theorem const_reframe (φ : a ≅ b) (α : a ≅ a') (β : b ≅ b') :
    ((const φ).reframe α β).Rel (const (α.symm ≪≫ φ ≪≫ β)) := by
  refine ⟨(degeneratePull S).mapIso α, ?_, ?_⟩
  · have e := Functor.congr_hom (degeneratePull_vertexPull S 0) α.hom
    simp only [Functor.comp_map, Functor.id_map] at e
    simp [const, e]
  · have e := Functor.congr_hom (degeneratePull_vertexPull S 1) α.hom
    simp only [Functor.comp_map, Functor.id_map] at e
    simp [const, e]

/-- Maps of simplicial categories send degenerate edges to degenerate edges. -/
theorem map_const {S' : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}} (η : S ⟶ S') (φ : a ≅ b) :
    ((const φ).map η).Rel (const ((η.app (op ⦋0⦌)).toFunctor.mapIso φ)) := by
  have h := congrArg (fun F => F.toFunctor.obj a) (η.naturality (SimplexCategory.σ (0 : Fin 1)).op)
  refine ⟨eqToIso h, ?_, ?_⟩
  all_goals simp [const, FramedEdge.map, eqToHom_map]

/-! ### Composites -/

variable {c : S.obj (op ⦋0⦌)}

/-- A face of a framed object of `S 2`. -/
def face (T : S.obj (op ⦋2⦌)) (j : Fin 3) {x y : S.obj (op ⦋0⦌)}
    (tx : (vertexPull S 2 ((SimplexCategory.δ j).toOrderHom 0)).obj T ≅ x)
    (ty : (vertexPull S 2 ((SimplexCategory.δ j).toOrderHom 1)).obj T ≅ y) : FramedEdge S x y :=
  ⟨(S.map (SimplexCategory.δ j).op).toFunctor.obj T,
    eqToIso (Functor.congr_obj (face_vertexPull j 0) T) ≪≫ tx,
    eqToIso (Functor.congr_obj (face_vertexPull j 1) T) ≪≫ ty⟩

/-- The side from the first to the middle vertex. -/
abbrev side₀₁ (T : S.obj (op ⦋2⦌)) (t₀ : (vertexPull S 2 0).obj T ≅ a)
    (t₁ : (vertexPull S 2 1).obj T ≅ b) : FramedEdge S a b :=
  face T 2 t₀ t₁

/-- The side from the middle to the last vertex. -/
abbrev side₁₂ (T : S.obj (op ⦋2⦌)) (t₁ : (vertexPull S 2 1).obj T ≅ b)
    (t₂ : (vertexPull S 2 2).obj T ≅ c) : FramedEdge S b c :=
  face T 0 t₁ t₂

/-- The long side. -/
abbrev side₀₂ (T : S.obj (op ⦋2⦌)) (t₀ : (vertexPull S 2 0).obj T ≅ a)
    (t₂ : (vertexPull S 2 2).obj T ≅ c) : FramedEdge S a c :=
  face T 1 t₀ t₂

/-- The two short sides of a framed object of `S 2` compose to the long one. -/
theorem isComposite_sides (hS₂ : LiftsVertices S 2) (T : S.obj (op ⦋2⦌))
    (t₀ : (vertexPull S 2 0).obj T ≅ a) (t₁ : (vertexPull S 2 1).obj T ≅ b)
    (t₂ : (vertexPull S 2 2).obj T ≅ c) :
    HoArrow.IsComposite ((side₀₁ T t₀ t₁).arrow hS) ((side₁₂ T t₁ t₂).arrow hS)
      ((side₀₂ T t₀ t₂).arrow hS) := by
  obtain ⟨T', e, h, he⟩ := hS₂ T ![a, b, c]
    (Fin.cases t₀ (Fin.cases t₁ (Fin.cases t₂ fun i => i.elim0)))
  have key : ∀ (j : Fin 3) {x y}
      (tx : (vertexPull S 2 ((SimplexCategory.δ j).toOrderHom 0)).obj T ≅ x)
      (ty : (vertexPull S 2 ((SimplexCategory.δ j).toOrderHom 1)).obj T ≅ y)
      (hx : (vertexPull S 2 ((SimplexCategory.δ j).toOrderHom 0)).obj T' = x)
      (hy : (vertexPull S 2 ((SimplexCategory.δ j).toOrderHom 1)).obj T' = y),
      (vertexPull S 2 _).map e.hom = tx.hom ≫ eqToHom hx.symm →
      (vertexPull S 2 _).map e.hom = ty.hom ≫ eqToHom hy.symm →
      (face T j tx ty).arrow hS =
        columnArrow ((S.map (SimplexCategory.δ j).op).toFunctor.obj T') := by
    intro j x y tx ty hx hy ex ey
    refine arrow_eq_columnArrow hS
      (h₀ := (Functor.congr_obj (face_vertexPull j 0) T').trans hx)
      (h₁ := (Functor.congr_obj (face_vertexPull j 1) T').trans hy)
      ⟨(S.map (SimplexCategory.δ j).op).toFunctor.mapIso e, ?_, ?_⟩
    · have e₀ := Functor.congr_hom (face_vertexPull j 0) e.hom
      simp only [Functor.comp_map] at e₀
      simp [face, e₀, ex]
    · have e₁ := Functor.congr_hom (face_vertexPull j 1) e.hom
      simp only [Functor.comp_map] at e₁
      simp [face, e₁, ey]
  rw [side₀₁, side₁₂, side₀₂, key 2 t₀ t₁ (h 0) (h 1) (he 0) (he 1),
    key 0 t₁ t₂ (h 1) (h 2) (he 1) (he 2), key 1 t₀ t₂ (h 0) (h 2) (he 0) (he 2)]
  exact isComposite_columnArrow T'

/-- The degenerate objects of `S 2` on an edge have this edge as two sides. -/
theorem degenerate_face (i : Fin 2) (j : Fin 3)
    (h : SimplexCategory.δ j ≫ SimplexCategory.σ i = 𝟙 _) :
    (S.map (SimplexCategory.σ i).op).toFunctor ⋙ (S.map (SimplexCategory.δ j).op).toFunctor =
      𝟭 _ := by
  rw [pull_comp, h, op_id, S.map_id]
  rfl

/-- The degenerate object of `S 2` on an edge at a vertex has a degenerate side. -/
theorem degenerate_side (i : Fin 2) (j : Fin 3) (v : Fin 2)
    (h : SimplexCategory.δ j ≫ SimplexCategory.σ i =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v) :
    (S.map (SimplexCategory.σ i).op).toFunctor ⋙ (S.map (SimplexCategory.δ j).op).toFunctor =
      vertexPull S 1 v ⋙ degeneratePull S := by
  rw [pull_comp, pull_comp, h]

/-- A vertex of a degenerate object of `S 2` is a vertex of the edge. -/
theorem degenerate_vertex (i : Fin 2) (v : Fin 3) :
    (S.map (SimplexCategory.σ i).op).toFunctor ⋙ vertexPull S 2 v =
      vertexPull S 1 ((SimplexCategory.σ i).toOrderHom v) :=
  (pull_comp S _ _).trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (S.map θ.op).toFunctor)
    (SimplexCategory.const_comp _ _ _))

variable {E : FramedEdge S a b}

/-- An isomorphism of objects composed with a framed edge changes its first frame. -/
theorem isComposite_const_left (hS₂ : LiftsVertices S 2) (φ : a' ≅ a) :
    HoArrow.IsComposite ((const φ).arrow hS) (E.arrow hS)
      ((E.reframe φ.symm (Iso.refl b)).arrow hS) := by
  let T := (S.map (SimplexCategory.σ (0 : Fin 2)).op).toFunctor.obj E.obj
  let ι : ∀ v : Fin 3, (vertexPull S 2 v).obj T ≅
      (vertexPull S 1 ((SimplexCategory.σ (0 : Fin 2)).toOrderHom v)).obj E.obj :=
    fun v => eqToIso (Functor.congr_obj (degenerate_vertex (S := S) 0 v) E.obj)
  have h := isComposite_sides hS hS₂ T (ι 0 ≪≫ E.left ≪≫ φ.symm) (ι 1 ≪≫ E.left)
    (ι 2 ≪≫ E.right)
  rw [arrow_eq_of_rel hS (E := side₀₁ T _ _) (E' := const φ), arrow_eq_of_rel hS
    (E := side₁₂ T _ _) (E' := E), arrow_eq_of_rel hS (E := side₀₂ T _ _)
    (E' := E.reframe φ.symm (Iso.refl b))] at h
  · exact h
  · refine ⟨eqToIso (Functor.congr_obj (degenerate_face (S := S) 0 1 ?_) E.obj), ?_, ?_⟩
    · ext x
      fin_cases x <;> rfl
    all_goals simp [side₀₂, face, ι, eqToHom_map]
    all_goals exact Eq.symm ((eqToIso_eqToIso_hom _ _ _).trans rfl)
  · refine ⟨eqToIso (Functor.congr_obj (degenerate_face (S := S) 0 0 ?_) E.obj), ?_, ?_⟩
    · ext x
      fin_cases x <;> rfl
    all_goals simp [side₁₂, face, ι, eqToHom_map]
    all_goals exact Eq.symm ((eqToIso_eqToIso_hom _ _ _).trans rfl)
  · refine ⟨eqToIso (Functor.congr_obj (degenerate_side (S := S) 0 2 0 ?_) E.obj) ≪≫
      (degeneratePull S).mapIso (E.left ≪≫ φ.symm), ?_, ?_⟩
    · ext x
      fin_cases x <;> rfl
    · have e := Functor.congr_hom (degeneratePull_vertexPull S 0) (E.left ≪≫ φ.symm).hom
      simp only [Functor.comp_map, Functor.id_map, Iso.trans_hom, Iso.symm_hom,
        Functor.map_comp] at e
      simp [side₀₁, face, ι, const, eqToHom_map, reassoc_of% e]
      exact Eq.symm ((eqToIso_eqToIso_hom _ _ _).trans rfl)
    · have e := Functor.congr_hom (degeneratePull_vertexPull S 1) (E.left ≪≫ φ.symm).hom
      simp only [Functor.comp_map, Functor.id_map, Iso.trans_hom, Iso.symm_hom,
        Functor.map_comp] at e
      simp [side₀₁, face, ι, const, eqToHom_map, reassoc_of% e]
      exact Eq.symm ((eqToIso_eqToIso_hom _ _ _).trans rfl)

/-- An isomorphism of objects and its inverse compose to the identity. -/
theorem isComposite_const_symm (hS₂ : LiftsVertices S 2) (φ : a ≅ b) :
    HoArrow.IsComposite ((const φ).arrow hS) ((const φ.symm).arrow hS)
      (HoArrow.id (X := column S) (isoNervePoint a)) := by
  have h := isComposite_const_left hS hS₂ (E := const φ.symm) φ
  have e : ((const φ.symm).reframe φ.symm (Iso.refl a)).Rel (const (Iso.refl a)) := by
    simpa using const_reframe φ.symm φ.symm (Iso.refl a)
  rwa [arrow_eq_of_rel hS e, arrow_const_refl] at h

/-- The arrow of an isomorphism of objects is invertible. -/
theorem isIso_arrow_const (hS₂ : LiftsVertices S 2) (φ : a ≅ b) :
    ((const φ).arrow hS).IsIso := by
  constructor
  · refine ⟨(const φ.symm).arrow hS, ?_⟩
    rw [src_arrow]
    exact isComposite_const_symm hS hS₂ φ
  · refine ⟨(const φ.symm).arrow hS, ?_⟩
    rw [tgt_arrow]
    exact isComposite_const_symm hS hS₂ φ.symm

end FramedEdge

end CobordismGeneral.Algebras
