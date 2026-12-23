/-
Chosen composites in a diagram of 2-categories over the finite pointed sets.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Triangles

/-!
# Chosen composites

The composites of 1-morphisms of a diagram of 2-categories over Segal's category `Γ` are chosen.
A morphism from the image of the composite of `u` and the first side of a triangle to `w` extends to
one from the image of the composite of `u` and the long side to that of `w` and the second side.

## Main definitions

* `FurtherProofs.CatC.comp u f`: the chosen composite.
* `FurtherProofs.CatC.compMap`, `unitor`: maps of the second factor and the unit law.
* `FurtherProofs.CatC.extend W`: extension of morphisms along a triangle.

## Main results

* `FurtherProofs.CatC.extend_extend`: extension is compatible with composition.
* `FurtherProofs.CatC.extend_unitor`, `extend_comp_unitor`: it is compatible with the unit laws.
* `FurtherProofs.CatC.compMap_extend`: it is natural in the triangle.
-/

open CategoryTheory HigherCat Simplicial Opposite

noncomputable section

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} [IsStringGamma Q] {m k l : SegalGamma}

/-- The chosen composite of two edges. -/
def comp (u f : Simplices Q 1 m) (h : (vertex 1).obj u = (vertex 0).obj f) : Simplices Q 1 m :=
  (Triangle.exists_triangle h).choose

/-- The chosen composite as a triangle. -/
def compTriangle (u f : Simplices Q 1 m) (h : (vertex 1).obj u = (vertex 0).obj f) :
    Triangle u f (comp u f h) :=
  (Triangle.exists_triangle h).choose_spec.some

/-- The map of composites given by a map of the second edges. -/
def compMap (u : Simplices Q 1 m) {f f' : Simplices Q 1 m} (φ : f ⟶ f')
    (h : (vertex 1).obj u = (vertex 0).obj f) (h' : (vertex 1).obj u = (vertex 0).obj f') :
    comp u f h ⟶ comp u f' h' :=
  (compTriangle u f h).map (compTriangle u f' h') (𝟙 u) φ

theorem compMap_id (u : Simplices Q 1 m) {f : Simplices Q 1 m}
    (h : (vertex 1).obj u = (vertex 0).obj f) : compMap u (𝟙 f) h h = 𝟙 (comp u f h) :=
  Triangle.map_self

theorem compMap_comp (u : Simplices Q 1 m) {f f' f'' : Simplices Q 1 m} (φ : f ⟶ f') (φ' : f' ⟶ f'')
    (h : (vertex 1).obj u = (vertex 0).obj f) (h' : (vertex 1).obj u = (vertex 0).obj f')
    (h'' : (vertex 1).obj u = (vertex 0).obj f'') :
    compMap u φ h h' ≫ compMap u φ' h' h'' = compMap u (φ ≫ φ') h h'' :=
  (Triangle.map_comp _ _ _ _).trans (congrArg (Triangle.map _ _ · _) (Category.comp_id _))

/-- The right unit law. -/
def unitor {u f : Simplices Q 1 m} {p : Simplices Q 0 m} (hu : (vertex 1).obj u = p)
    (hf : f = one.obj p) (h : (vertex 1).obj u = (vertex 0).obj f) : comp u f h ⟶ u :=
  (compTriangle u f h).map (Triangle.right hu) (𝟙 u) (eqToHom hf)

instance isIso_unitor {u f : Simplices Q 1 m} {p : Simplices Q 0 m} (hu : (vertex 1).obj u = p)
    (hf : f = one.obj p) (h : (vertex 1).obj u = (vertex 0).obj f) : IsIso (unitor hu hf h) := by
  unfold unitor
  infer_instance

theorem compMap_unitor {u f f' : Simplices Q 1 m} {p p' : Simplices Q 0 m}
    (hu : (vertex 1).obj u = p) (hf : f' = one.obj p) (h' : (vertex 1).obj u = (vertex 0).obj f')
    (hu' : (vertex 1).obj u = p') (hf' : f = one.obj p') (h : (vertex 1).obj u = (vertex 0).obj f)
    (e : f = f') : compMap u (eqToHom e) h h' ≫ unitor hu hf h' = unitor hu' hf' h := by
  subst e
  obtain rfl : p = p' := hu.symm.trans hu'
  exact (congrArg (· ≫ _) (compMap_id u h)).trans (Category.id_comp _)

section

variable {u f₀₁ f₁₂ f₀₂ : Simplices Q 1 m} (W : Triangle f₀₁ f₁₂ f₀₂)
  (hu : (vertex 1).obj u = (vertex 0).obj f₀₁) (g : m ⟶ k) {w : Simplices Q 1 k}

theorem vertex_comp (f : Simplices Q 1 m) (hu : (vertex 1).obj u = (vertex 0).obj f)
    (a : (Images.push g).obj (comp u f hu) ⟶ w) :
    (vertex 1).obj w = (Images.push g).obj ((vertex 1).obj f) :=
  (IsDiscrete.eq_of_hom ((vertex 1).map a)).symm.trans
    (congrArg (Images.push g).obj (compTriangle u f hu).vertex_long_one)

/-- A morphism from the composite of `u` with the first side of a triangle extends to one between
the composites with the other sides. -/
def extend (a : (Images.push g).obj (comp u f₀₁ hu) ⟶ w) :
    (Images.push g).obj (comp u f₀₂ (hu.trans W.vertex_long_zero.symm)) ⟶
      comp w ((Images.push g).obj f₁₂) ((vertex_comp g f₀₁ hu a).trans
        (congrArg (Images.push g).obj W.vertex_fst_snd)) :=
  let V := compTriangle (comp u f₀₁ hu) f₁₂
    ((compTriangle u f₀₁ hu).vertex_long_one.trans W.vertex_fst_snd)
  (Images.push g).map ((compTriangle u f₀₂ _).map
    (Triangle.exists_isTetra (compTriangle u f₀₁ hu) V W).choose (𝟙 _) (𝟙 _)) ≫
      (V.push g).map (compTriangle w _ _) a (𝟙 _)

theorem map_extend (a : (Images.push g).obj (comp u f₀₁ hu) ⟶ w)
    {a₀₁ a₁₂ a₂₃ a₀₂ a₁₃ a₀₃ : Simplices Q 1 m} {V₀₁₂ : Triangle a₀₁ a₁₂ a₀₂}
    {V₀₂₃ : Triangle a₀₂ a₂₃ a₀₃} {V₁₂₃ : Triangle a₁₂ a₂₃ a₁₃} {V₀₁₃ : Triangle a₀₁ a₁₃ a₀₃}
    (H : IsTetra V₀₁₂ V₀₂₃ V₁₂₃ V₀₁₃) (p : a₀₁ ⟶ u) (q : a₁₂ ⟶ f₀₁) (r : a₂₃ ⟶ f₁₂) :
    (Images.push g).map (V₀₁₃.map (compTriangle u f₀₂ (hu.trans W.vertex_long_zero.symm)) p
        (V₁₂₃.map W q r)) ≫ extend W hu g a =
      (V₀₂₃.push g).map (compTriangle w _ _)
        ((Images.push g).map (V₀₁₂.map (compTriangle u f₀₁ hu) p q) ≫ a)
        ((Images.push g).map r) := by
  rw [extend, ← Category.assoc, ← Functor.map_comp, Triangle.map_comp, Category.comp_id,
    Category.comp_id, ← H.map_map (Triangle.exists_isTetra (compTriangle u f₀₁ hu) _ W).choose_spec,
    ← Triangle.push_map, Triangle.map_comp, Category.comp_id]

/-- Extension is compatible with composition. -/
theorem extend_extend {f₂₃ f₁₃ f₀₃ : Simplices Q 1 m} {W : Triangle f₀₁ f₁₂ f₀₂}
    {W₀₂₃ : Triangle f₀₂ f₂₃ f₀₃} {W₁₂₃ : Triangle f₁₂ f₂₃ f₁₃} {W₀₁₃ : Triangle f₀₁ f₁₃ f₀₃}
    (H : IsTetra W W₀₂₃ W₁₂₃ W₀₁₃) (g' : k ⟶ l) {z : Simplices Q 1 l}
    (a : (Images.push g).obj (comp u f₀₁ hu) ⟶ w)
    (hw : (vertex 1).obj w = (vertex 0).obj ((Images.push g).obj f₁₂))
    (b : (Images.push g').obj (comp w ((Images.push g).obj f₁₂) hw) ⟶ z) :
    extend W₀₂₃ (hu.trans W.vertex_long_zero.symm) (g ≫ g')
        ((Images.push g').map (extend W hu g a) ≫ b) =
      (Images.push g').map (extend W₀₁₃ hu g a) ≫ extend (W₁₂₃.push g) hw g' b := by
  let T₁ := compTriangle u f₀₁ hu
  let T₂ := compTriangle (comp u f₀₁ hu) f₁₂ (T₁.vertex_long_one.trans W.vertex_fst_snd)
  let T₃ := compTriangle (comp (comp u f₀₁ hu) f₁₂ (T₁.vertex_long_one.trans W.vertex_fst_snd)) f₂₃
    (T₂.vertex_long_one.trans W₁₂₃.vertex_fst_snd)
  obtain ⟨V₀₂, H₁⟩ := Triangle.exists_isTetra T₁ T₂ W
  obtain ⟨V₁₃, H₂⟩ := Triangle.exists_isTetra T₂ T₃ W₁₂₃
  obtain ⟨V₀₃, H₃⟩ := Triangle.exists_isTetra T₁ V₁₃ W₀₁₃
  have e₁ := map_extend W hu g a H₁ (𝟙 u) (𝟙 f₀₁) (𝟙 f₁₂)
  have e₂ := map_extend W₀₂₃ (hu.trans W.vertex_long_zero.symm) (g ≫ g')
    ((Images.push g').map (extend W hu g a) ≫ b) (H.last H₁ H₂ H₃) (𝟙 u) (𝟙 f₀₂) (𝟙 f₂₃)
  have e₃ := map_extend W₀₁₃ hu g a H₃ (𝟙 u) (𝟙 f₀₁) (𝟙 f₁₃)
  have e₄ := map_extend (W₁₂₃.push g) hw g' b (H₂.push g) a (𝟙 _) (𝟙 _)
  have hT : T₁.map (compTriangle u f₀₁ hu) (𝟙 u) (𝟙 f₀₁) = 𝟙 _ := Triangle.map_self
  simp only [Triangle.map_self, CategoryTheory.Functor.map_id] at e₁ e₂ e₃ e₄
  rw [hT, CategoryTheory.Functor.map_id, Category.id_comp] at e₁ e₃
  refine (cancel_epi ((Images.push (g ≫ g')).map (V₀₃.map (compTriangle u f₀₃
    (hu.trans W₀₁₃.vertex_long_zero.symm)) (𝟙 u) (𝟙 f₀₃)))).1 (e₂.trans ?_)
  have h₁ : (Images.push (g ≫ g')).map (V₀₂.map (compTriangle u f₀₂
      (hu.trans W.vertex_long_zero.symm)) (𝟙 u) (𝟙 f₀₂)) ≫
        (Images.push g').map (extend W hu g a) ≫ b = _ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b)
      (((Images.push g').map_comp _ _).symm.trans (congrArg (Images.push g').map e₁)))
  have h₃ : (Images.push (g ≫ g')).map (V₀₃.map (compTriangle u f₀₃
      (hu.trans W₀₁₃.vertex_long_zero.symm)) (𝟙 u) (𝟙 f₀₃)) ≫
        (Images.push g').map (extend W₀₁₃ hu g a) ≫ extend (W₁₂₃.push g) hw g' b = _ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ extend (W₁₂₃.push g) hw g' b)
      (((Images.push g').map_comp _ _).symm.trans (congrArg (Images.push g').map e₃)))
  rw [h₁]
  exact e₄.symm.trans h₃.symm

/-- The extension of a morphism after the unit law. -/
theorem extend_map_unitor {p : Simplices Q 0 m} (W : Triangle f₀₁ f₁₂ f₁₂) (hf : f₀₁ = one.obj p)
    (hu₁ : (vertex 1).obj u = p) (hf₁ : (vertex 0).obj f₁₂ = p)
    (hW : W.map (Triangle.left hf₁) (eqToHom hf) (𝟙 _) = 𝟙 _) (a : (Images.push g).obj u ⟶ w)
    (hw : (vertex 1).obj w = (vertex 0).obj ((Images.push g).obj f₁₂)) :
    extend W hu g ((Images.push g).map (unitor hu₁ hf hu) ≫ a) =
      ((compTriangle u f₁₂ (hu.trans W.vertex_long_zero.symm)).push g).map (compTriangle w _ hw) a
        (𝟙 _) := by
  have hW' : (Triangle.left hf₁).map W (eqToHom hf.symm) (𝟙 _) = 𝟙 _ := by
    have := congrArg ((Triangle.left hf₁).map W (eqToHom hf.symm) (𝟙 _) ≫ ·) hW
    simpa [Triangle.map_comp, Triangle.map_self] using this.symm
  have h := map_extend W hu g ((Images.push g).map (unitor hu₁ hf hu) ≫ a) (IsTetra.middle
    (compTriangle u f₁₂ (hu.trans W.vertex_long_zero.symm)) hu₁ hf₁) (𝟙 u) (eqToHom hf.symm)
      (𝟙 f₁₂)
  have e : (Triangle.right hu₁).map (compTriangle u f₀₁ hu) (𝟙 u) (eqToHom hf.symm) ≫
      unitor hu₁ hf hu = 𝟙 _ := by
    simp [unitor, Triangle.map_comp, Triangle.map_self]
  rw [hW', Triangle.map_self, CategoryTheory.Functor.map_id, Category.id_comp] at h
  refine h.trans (congr (congrArg (Triangle.map _ _) ?_) ((Images.push g).map_id f₁₂))
  rw [← Category.assoc, ← Functor.map_comp, e, CategoryTheory.Functor.map_id]
  exact Category.id_comp a

/-- The extension of the unit law is the identity. -/
theorem extend_unitor {p : Simplices Q 0 m} (W : Triangle f₀₁ f₁₂ f₁₂) (hf : f₀₁ = one.obj p)
    (hu₁ : (vertex 1).obj u = p) (hf₁ : (vertex 0).obj f₁₂ = p)
    (hW : W.map (Triangle.left hf₁) (eqToHom hf) (𝟙 _) = 𝟙 _) :
    extend W hu (𝟙 m) (unitor hu₁ hf hu) = 𝟙 (comp u f₁₂ (hu.trans W.vertex_long_zero.symm)) := by
  have h := extend_map_unitor hu (𝟙 m) W hf hu₁ hf₁ hW (𝟙 u) (hu.trans W.vertex_long_zero.symm)
  have e : (Images.push (𝟙 m)).map (unitor hu₁ hf hu) ≫ 𝟙 u = unitor hu₁ hf hu :=
    Category.comp_id _
  rw [e] at h
  exact h.trans Triangle.map_self

/-- The unit law after an extension. -/
theorem extend_comp_unitor {p : Simplices Q 0 m} (W : Triangle f₀₁ f₁₂ f₀₁) (hf : f₁₂ = one.obj p)
    (hf₁ : (vertex 1).obj f₀₁ = p)
    (hW : W.map (Triangle.right hf₁) (𝟙 _) (eqToHom hf) = 𝟙 _)
    (a : (Images.push g).obj (comp u f₀₁ hu) ⟶ w)
    (hw : (vertex 1).obj w = (Images.push g).obj p)
    (hw' : (vertex 1).obj w = (vertex 0).obj ((Images.push g).obj f₁₂)) :
    extend W hu g a ≫ unitor hw (congrArg (Images.push g).obj hf) hw' = a := by
  have hW' : (Triangle.right hf₁).map W (𝟙 _) (eqToHom hf.symm) = 𝟙 _ := by
    have := congrArg ((Triangle.right hf₁).map W (𝟙 _) (eqToHom hf.symm) ≫ ·) hW
    simpa [Triangle.map_comp, Triangle.map_self] using this.symm
  have hc := (compTriangle u f₀₁ hu).vertex_long_one.trans hf₁
  have h := map_extend W hu g a (IsTetra.end (compTriangle u f₀₁ hu) hc hf₁) (𝟙 u) (𝟙 f₀₁)
    (eqToHom hf.symm)
  rw [hW', Triangle.map_self, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
    at h
  refine (congrArg (· ≫ unitor hw (congrArg (Images.push g).obj hf) hw') h).trans
    ((Triangle.map_comp (V'' := Triangle.right hw) a ((Images.push g).map (eqToHom hf.symm)) (𝟙 w)
      (eqToHom (congrArg (Images.push g).obj hf))).trans ?_)
  rw [Triangle.push_right, Category.comp_id, eqToHom_map]
  exact (congrArg (Triangle.map _ _ a) (eqToHom_trans _ _)).trans
    (Triangle.right_map_right _ hw a _)

/-- Extension is natural in the triangle. -/
theorem compMap_extend {f₀₁' f₁₂' f₀₂' : Simplices Q 1 m} (W' : Triangle f₀₁' f₁₂' f₀₂')
    (hu' : (vertex 1).obj u = (vertex 0).obj f₀₁') (φ₀₁ : f₀₁ ⟶ f₀₁') (φ₁₂ : f₁₂ ⟶ f₁₂')
    (φ₀₂ : f₀₂ ⟶ f₀₂') (hφ : W.map W' φ₀₁ φ₁₂ = φ₀₂) (a : (Images.push g).obj (comp u f₀₁' hu') ⟶ w)
    (hw : (vertex 1).obj w = (vertex 0).obj ((Images.push g).obj f₁₂))
    (hw' : (vertex 1).obj w = (vertex 0).obj ((Images.push g).obj f₁₂')) :
    (Images.push g).map (compMap u φ₀₂ (hu.trans W.vertex_long_zero.symm)
        (hu'.trans W'.vertex_long_zero.symm)) ≫ extend W' hu' g a =
      extend W hu g ((Images.push g).map (compMap u φ₀₁ hu hu') ≫ a) ≫
        compMap w ((Images.push g).map φ₁₂) hw hw' := by
  subst hφ
  obtain ⟨V, H⟩ := Triangle.exists_isTetra (compTriangle u f₀₁ hu) (compTriangle (comp u f₀₁ hu) f₁₂
    ((compTriangle u f₀₁ hu).vertex_long_one.trans W.vertex_fst_snd)) W
  have e := map_extend W hu g ((Images.push g).map (compMap u φ₀₁ hu hu') ≫ a) H (𝟙 u) (𝟙 f₀₁)
    (𝟙 f₁₂)
  have e' := map_extend W' hu' g a H (𝟙 u) φ₀₁ φ₁₂
  rw [Triangle.map_self, Triangle.map_self, CategoryTheory.Functor.map_id, Category.id_comp] at e
  refine (cancel_epi ((Images.push g).map (V.map (compTriangle u f₀₂
    (hu.trans W.vertex_long_zero.symm)) (𝟙 u) (𝟙 f₀₂)))).1 ?_
  have h : V.map (compTriangle u f₀₂ (hu.trans W.vertex_long_zero.symm)) (𝟙 u) (𝟙 f₀₂) ≫
      compMap u (W.map W' φ₀₁ φ₁₂) (hu.trans W.vertex_long_zero.symm)
        (hu'.trans W'.vertex_long_zero.symm) = V.map (compTriangle u f₀₂'
          (hu'.trans W'.vertex_long_zero.symm)) (𝟙 u) (W.map W' φ₀₁ φ₁₂) := by
    rw [compMap, Triangle.map_comp, Category.id_comp, Category.id_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ extend W' hu' g a)
    (((Images.push g).map_comp _ _).symm.trans (congrArg (Images.push g).map h))).trans
      (e'.trans ?_))
  refine Eq.trans ?_ ((congrArg (· ≫ compMap w ((Images.push g).map φ₁₂) hw hw') e).symm.trans
    (Category.assoc _ _ _))
  refine Eq.trans ?_ (Triangle.map_comp _ _ _ _).symm
  have h' : (Images.push g).map (𝟙 f₁₂) ≫ (Images.push g).map φ₁₂ = (Images.push g).map φ₁₂ :=
    (congrArg (· ≫ (Images.push g).map φ₁₂) ((Images.push g).map_id f₁₂)).trans (Category.id_comp _)
  exact congr (congrArg (Triangle.map _ _) (Category.comp_id _).symm) h'.symm

end

end FurtherProofs.CatC

end
