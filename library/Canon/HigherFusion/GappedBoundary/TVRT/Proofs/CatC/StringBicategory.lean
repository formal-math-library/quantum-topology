/-
The bicategory of a diagram of 2-categories given by strings.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Composites
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The bicategory of strings

The strings over a finite pointed set form a bicategory: its 1-morphisms are the strings of length
one, and they compose by the chosen composites.

## Main definitions

* `FurtherProofs.CatC.StringBicat Q m`: the bicategory of the strings over `⟨m⟩`.
* `FurtherProofs.CatC.StringBicat.compIso V`: the composite as the long side of a triangle.
-/

open CategoryTheory HigherCat Simplicial Opposite Bicategory

noncomputable section

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} [IsStringGamma Q] {m : SegalGamma}

section

variable {f g h : Simplices Q 1 m}

/-- Isomorphisms of the two short sides of triangles induce one of the long sides. -/
@[simps]
def Triangle.mapIso {a b c a' b' c' : Simplices Q 1 m} (V : Triangle a b c) (V' : Triangle a' b' c')
    (p : a ≅ a') (q : b ≅ b') : c ≅ c' where
  hom := V.map V' p.hom q.hom
  inv := V'.map V p.inv q.inv
  hom_inv_id := by rw [map_comp, p.hom_inv_id, q.hom_inv_id, map_self]
  inv_hom_id := by rw [map_comp, p.inv_hom_id, q.inv_hom_id, map_self]

theorem Triangle.map_comp_left {a b b' b'' c c' c'' : Simplices Q 1 m} (V : Triangle a b c)
    (V' : Triangle a b' c') (V'' : Triangle a b'' c'') (q : b ⟶ b') (q' : b' ⟶ b'') :
    V.map V'' (𝟙 a) (q ≫ q') = V.map V' (𝟙 a) q ≫ V'.map V'' (𝟙 a) q' := by
  rw [map_comp, Category.comp_id]

theorem Triangle.map_comp_right {a a' a'' b c c' c'' : Simplices Q 1 m} (V : Triangle a b c)
    (V' : Triangle a' b c') (V'' : Triangle a'' b c'') (p : a ⟶ a') (p' : a' ⟶ a'') :
    V.map V'' (p ≫ p') (𝟙 b) = V.map V' p (𝟙 b) ≫ V'.map V'' p' (𝟙 b) := by
  rw [map_comp, Category.comp_id]

theorem Triangle.map_exchange {a a' b b' c c' c'' c₃ : Simplices Q 1 m} (V : Triangle a b c)
    (V' : Triangle a b' c') (V'' : Triangle a' b c'') (V₃ : Triangle a' b' c₃) (p : a ⟶ a')
    (q : b ⟶ b') :
    V.map V' (𝟙 a) q ≫ V'.map V₃ p (𝟙 b') = V.map V'' p (𝟙 b) ≫ V''.map V₃ (𝟙 a') q := by
  rw [map_comp, map_comp, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]

/-- The associator of the chosen composites. -/
def assoc (hf : (vertex 1).obj f = (vertex 0).obj g) (hg : (vertex 1).obj g = (vertex 0).obj h) :
    comp (comp f g hf) h ((compTriangle f g hf).vertex_long_one.trans hg) ≅
      comp f (comp g h hg) (hf.trans (compTriangle g h hg).vertex_long_zero.symm) :=
  (Triangle.exists_isTetra (compTriangle f g hf) (compTriangle (comp f g hf) h _)
    (compTriangle g h hg)).choose.mapIso (compTriangle f _ _) (Iso.refl f) (Iso.refl _)

theorem map_assoc (hf : (vertex 1).obj f = (vertex 0).obj g)
    (hg : (vertex 1).obj g = (vertex 0).obj h) {a b c ab bc abc : Simplices Q 1 m}
    {V : Triangle a b ab} {W : Triangle ab c abc} {V' : Triangle b c bc} {W' : Triangle a bc abc}
    (H : IsTetra V W V' W') (p : a ⟶ f) (q : b ⟶ g) (r : c ⟶ h) :
    W.map (compTriangle (comp f g hf) h ((compTriangle f g hf).vertex_long_one.trans hg))
        (V.map (compTriangle f g hf) p q) r ≫ (assoc hf hg).hom =
      W'.map (compTriangle f _ (hf.trans (compTriangle g h hg).vertex_long_zero.symm)) p
        (V'.map (compTriangle g h hg) q r) := by
  rw [assoc, Triangle.mapIso_hom, Iso.refl_hom, Iso.refl_hom, H.map_map (Triangle.exists_isTetra
    (compTriangle f g hf) _ (compTriangle g h hg)).choose_spec, Triangle.map_comp, Category.comp_id,
    Category.comp_id]

/-- The associator is natural. -/
theorem assoc_naturality (hf : (vertex 1).obj f = (vertex 0).obj g)
    (hg : (vertex 1).obj g = (vertex 0).obj h) {f' g' h' : Simplices Q 1 m}
    (hf' : (vertex 1).obj f' = (vertex 0).obj g') (hg' : (vertex 1).obj g' = (vertex 0).obj h')
    (p : f ⟶ f') (q : g ⟶ g') (r : h ⟶ h') :
    (compTriangle (comp f g hf) h ((compTriangle f g hf).vertex_long_one.trans hg)).map
        (compTriangle (comp f' g' hf') h' ((compTriangle f' g' hf').vertex_long_one.trans hg'))
          ((compTriangle f g hf).map (compTriangle f' g' hf') p q) r ≫ (assoc hf' hg').hom =
      (assoc hf hg).hom ≫ (compTriangle f _ (hf.trans
        (compTriangle g h hg).vertex_long_zero.symm)).map (compTriangle f' _ (hf'.trans
          (compTriangle g' h' hg').vertex_long_zero.symm)) p
            ((compTriangle g h hg).map (compTriangle g' h' hg') q r) := by
  rw [map_assoc hf' hg' (Triangle.exists_isTetra (compTriangle f g hf) _
    (compTriangle g h hg)).choose_spec, assoc, Triangle.mapIso_hom, Triangle.map_comp,
    Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.id_comp]

theorem assoc_conj (hf : (vertex 1).obj f = (vertex 0).obj g)
    (hg : (vertex 1).obj g = (vertex 0).obj h) {f' g' h' : Simplices Q 1 m}
    (hf' : (vertex 1).obj f' = (vertex 0).obj g') (hg' : (vertex 1).obj g' = (vertex 0).obj h')
    (p : f ⟶ f') (q : g ⟶ g') (r : h ⟶ h') :
    (compTriangle (comp f g hf) h ((compTriangle f g hf).vertex_long_one.trans hg)).map
        (compTriangle (comp f' g' hf') h' ((compTriangle f' g' hf').vertex_long_one.trans hg'))
          ((compTriangle f g hf).map (compTriangle f' g' hf') p q) r =
      (assoc hf hg).hom ≫ (compTriangle f _ (hf.trans
        (compTriangle g h hg).vertex_long_zero.symm)).map (compTriangle f' _ (hf'.trans
          (compTriangle g' h' hg').vertex_long_zero.symm)) p
            ((compTriangle g h hg).map (compTriangle g' h' hg') q r) ≫ (assoc hf' hg').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, assoc_naturality]

theorem assoc_conj' (hf : (vertex 1).obj f = (vertex 0).obj g)
    (hg : (vertex 1).obj g = (vertex 0).obj h) {f' g' h' : Simplices Q 1 m}
    (hf' : (vertex 1).obj f' = (vertex 0).obj g') (hg' : (vertex 1).obj g' = (vertex 0).obj h')
    (p : f ⟶ f') (q : g ⟶ g') (r : h ⟶ h') :
    (compTriangle f _ (hf.trans (compTriangle g h hg).vertex_long_zero.symm)).map
        (compTriangle f' _ (hf'.trans (compTriangle g' h' hg').vertex_long_zero.symm)) p
          ((compTriangle g h hg).map (compTriangle g' h' hg') q r) =
      (assoc hf hg).inv ≫ (compTriangle (comp f g hf) h
        ((compTriangle f g hf).vertex_long_one.trans hg)).map (compTriangle (comp f' g' hf') h'
          ((compTriangle f' g' hf').vertex_long_one.trans hg'))
            ((compTriangle f g hf).map (compTriangle f' g' hf') p q) r ≫ (assoc hf' hg').hom := by
  rw [Iso.eq_inv_comp, assoc_naturality]

/-- The pentagon. -/
theorem pentagon {i : Simplices Q 1 m} (hf : (vertex 1).obj f = (vertex 0).obj g)
    (hg : (vertex 1).obj g = (vertex 0).obj h) (hh : (vertex 1).obj h = (vertex 0).obj i) :
    (compTriangle _ i (((compTriangle _ h
        ((compTriangle f g hf).vertex_long_one.trans hg)).vertex_long_one.trans hh))).map
          (compTriangle _ i ((compTriangle f _ (hf.trans
            (compTriangle g h hg).vertex_long_zero.symm)).vertex_long_one.trans
              ((compTriangle g h hg).vertex_long_one.trans hh))) (assoc hf hg).hom (𝟙 i) ≫
      (assoc (hf.trans (compTriangle g h hg).vertex_long_zero.symm)
        ((compTriangle g h hg).vertex_long_one.trans hh)).hom ≫
      (compTriangle f _ _).map (compTriangle f _ _) (𝟙 f) (assoc hg hh).hom =
    (assoc ((compTriangle f g hf).vertex_long_one.trans hg) hh).hom ≫
      (assoc hf (hg.trans (compTriangle h i hh).vertex_long_zero.symm)).hom := by
  let V₀₁₂ := compTriangle f g hf
  let V₀₂₃ := compTriangle (comp f g hf) h (V₀₁₂.vertex_long_one.trans hg)
  let V₀₃₄ := compTriangle _ i (V₀₂₃.vertex_long_one.trans hh)
  let V₁₂₃ := compTriangle g h hg
  let V₁₃₄ := compTriangle (comp g h hg) i (V₁₂₃.vertex_long_one.trans hh)
  let V₂₃₄ := compTriangle h i hh
  obtain ⟨V₀₁₃, H₁⟩ := Triangle.exists_isTetra V₀₁₂ V₀₂₃ V₁₂₃
  obtain ⟨V₀₂₄, H₂⟩ := Triangle.exists_isTetra V₀₂₃ V₀₃₄ V₂₃₄
  obtain ⟨V₁₂₄, H⟩ := Triangle.exists_isTetra V₁₂₃ V₁₃₄ V₂₃₄
  obtain ⟨V₀₁₄, H₃⟩ := Triangle.exists_isTetra V₀₁₂ V₀₂₄ V₁₂₄
  have e₁ := map_assoc hf hg H₁ (𝟙 f) (𝟙 g) (𝟙 h)
  have e₂ := map_assoc (V₀₁₂.vertex_long_one.trans hg) hh H₂ (𝟙 _) (𝟙 h) (𝟙 i)
  have e := map_assoc hg hh H (𝟙 g) (𝟙 h) (𝟙 i)
  have e₃ := map_assoc hf (hg.trans V₂₃₄.vertex_long_zero.symm) H₃ (𝟙 f) (𝟙 g) (𝟙 _)
  have e₄ := map_assoc (hf.trans V₁₂₃.vertex_long_zero.symm) (V₁₂₃.vertex_long_one.trans hh)
    (H.last H₁ H₂ H₃) (𝟙 f) (𝟙 _) (𝟙 i)
  simp only [V₀₁₂, V₀₂₃, V₀₃₄, V₁₂₃, V₁₃₄, V₂₃₄, Triangle.map_self, Category.id_comp]
    at e e₁ e₂ e₃ e₄
  rw [e₂, e₃, e₁, ← Category.assoc, e₄, e, Triangle.map_comp, Category.id_comp, Category.id_comp]

/-- The triangle law. -/
theorem triangle {p : Simplices Q 0 m} (hf : (vertex 1).obj f = p) (hg : (vertex 0).obj g = p)
    (hf' : (vertex 1).obj f = (vertex 0).obj (one.obj p))
    (hg' : (vertex 1).obj (one.obj p) = (vertex 0).obj g) :
    (assoc hf' hg').hom ≫ (compTriangle f _ (hf'.trans
        (compTriangle (one.obj p) g hg').vertex_long_zero.symm)).map (compTriangle f g
          (hf.trans hg.symm)) (𝟙 f)
        ((compTriangle (one.obj p) g hg').map (Triangle.left hg) (𝟙 _) (𝟙 g)) =
      (compTriangle _ g ((compTriangle f _ hf').vertex_long_one.trans hg')).map
        (compTriangle f g (hf.trans hg.symm))
          ((compTriangle f (one.obj p) hf').map (Triangle.right hf) (𝟙 f) (𝟙 _)) (𝟙 g) := by
  have e := map_assoc hf' hg' (IsTetra.middle (compTriangle f g (hf.trans hg.symm)) hf hg) (𝟙 f)
    (𝟙 _) (𝟙 g)
  refine (cancel_epi ((compTriangle f g (hf.trans hg.symm)).map (compTriangle _ g
    ((compTriangle f _ hf').vertex_long_one.trans hg')) ((Triangle.right hf).map
      (compTriangle f (one.obj p) hf') (𝟙 f) (𝟙 _)) (𝟙 g))).1 ?_
  rw [← Category.assoc, e]
  simp [Triangle.map_comp, Triangle.map_self]

theorem left_conj {p : Simplices Q 0 m} {c c' : Simplices Q 1 m} (hf : (vertex 0).obj f = p)
    (hg : (vertex 0).obj g = p) (V : Triangle (one.obj p) f c) (V' : Triangle (one.obj p) g c')
    (η : f ⟶ g) : V.map V' (𝟙 _) η =
      V.map (Triangle.left hf) (𝟙 _) (𝟙 f) ≫ η ≫ (Triangle.left hg).map V' (𝟙 _) (𝟙 g) := by
  have h := Triangle.left_map_left hf hg η rfl
  rw [eqToHom_refl] at h
  conv_rhs => rw [← h]
  simp [Triangle.map_comp]

theorem right_conj {p : Simplices Q 0 m} {c c' : Simplices Q 1 m} (hf : (vertex 1).obj f = p)
    (hg : (vertex 1).obj g = p) (V : Triangle f (one.obj p) c) (V' : Triangle g (one.obj p) c')
    (η : f ⟶ g) : V.map V' η (𝟙 _) =
      V.map (Triangle.right hf) (𝟙 f) (𝟙 _) ≫ η ≫ (Triangle.right hg).map V' (𝟙 g) (𝟙 _) := by
  have h := Triangle.right_map_right hf hg η rfl
  rw [eqToHom_refl] at h
  conv_rhs => rw [← h]
  simp [Triangle.map_comp]

end

variable (Q m) in
/-- The bicategory of strings over `⟨m⟩`. -/
def StringBicat : Type :=
  Simplices Q 0 m

namespace StringBicat

/-- A point as an object. -/
abbrev of (x : Simplices Q 0 m) : StringBicat Q m :=
  x

/-- The 1-morphisms are the strings of length one with given ends. -/
structure Hom (x y : StringBicat Q m) : Type where
  /-- The string. -/
  val : Simplices Q 1 m
  source : (vertex 0).obj val = x
  target : (vertex 1).obj val = y

instance (x y : StringBicat Q m) : Category (Hom x y) where
  Hom u w := u.val ⟶ w.val
  id u := 𝟙 u.val
  comp a b := a ≫ b

omit [IsStringGamma Q] in
theorem vertex_one_obj (x : Simplices Q 0 m) (k : Fin 2) : (vertex k).obj (one.obj x) = x :=
  (Functor.congr_obj (face_comp (r := 𝟙 ⦋0⦌) (Subsingleton.elim _ _)) x).trans
    (Functor.congr_obj (face_id 0) x)

/-- The identities. -/
@[simps]
def one (x : StringBicat Q m) : Hom x x :=
  ⟨CatC.one.obj x, vertex_one_obj x 0, vertex_one_obj x 1⟩

variable {x y z : StringBicat Q m}

/-- The composites. -/
@[simps]
def comp (f : Hom x y) (g : Hom y z) : Hom x z where
  val := CatC.comp f.val g.val (f.target.trans g.source.symm)
  source := (compTriangle _ _ _).vertex_long_zero.trans f.source
  target := (compTriangle _ _ _).vertex_long_one.trans g.target

/-- The triangle of a composite. -/
abbrev triangle (f : Hom x y) (g : Hom y z) : Triangle f.val g.val (comp f g).val :=
  compTriangle f.val g.val (f.target.trans g.source.symm)

/-- Isomorphisms of strings. -/
@[simps]
def isoMk {u v : Hom x y} (e : u.val ≅ v.val) : u ≅ v :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

instance : Bicategory (StringBicat Q m) where
  Hom := Hom
  id := one
  comp := comp
  homCategory := inferInstance
  whiskerLeft {x y z} f g g' η := (triangle f g).map (triangle f g') (𝟙 f.val) η
  whiskerRight {x y z f f'} η g := (triangle f g).map (triangle f' g) η (𝟙 g.val)
  associator f g h := isoMk (assoc (f.target.trans g.source.symm) (g.target.trans h.source.symm))
  leftUnitor f := isoMk ((triangle (one _) f).mapIso (Triangle.left f.source) (Iso.refl _)
    (Iso.refl _))
  rightUnitor f := isoMk ((triangle f (one _)).mapIso (Triangle.right f.target) (Iso.refl _)
    (Iso.refl _))
  whiskerLeft_id f g := Triangle.map_self
  whiskerLeft_comp f g h i η θ := Triangle.map_comp_left (triangle f g) (triangle f h)
    (triangle f i) η θ
  id_whiskerLeft {a b f g} η := left_conj f.source g.source (triangle (one a) f)
    (triangle (one a) g) η
  comp_whiskerLeft f g h h' η := by
    have := assoc_conj (f.target.trans g.source.symm) (g.target.trans h.source.symm)
      (f.target.trans g.source.symm) (g.target.trans h'.source.symm) (𝟙 f.val) (𝟙 g.val) η
    rwa [Triangle.map_self] at this
  id_whiskerRight f g := Triangle.map_self
  comp_whiskerRight {a b c f g h} η θ i := Triangle.map_comp_right (triangle f i) (triangle g i)
    (triangle h i) η θ
  whiskerRight_id {a b f g} η := right_conj f.target g.target (triangle f (one b))
    (triangle g (one b)) η
  whiskerRight_comp {a b c d f f'} η g h := by
    have := assoc_conj' (f.target.trans g.source.symm) (g.target.trans h.source.symm)
      (f'.target.trans g.source.symm) (g.target.trans h.source.symm) η (𝟙 g.val) (𝟙 h.val)
    rwa [Triangle.map_self] at this
  whisker_assoc f g g' η h := assoc_conj (f.target.trans g.source.symm)
    (g.target.trans h.source.symm) (f.target.trans g'.source.symm) (g'.target.trans h.source.symm)
      (𝟙 f.val) η (𝟙 h.val)
  whisker_exchange {a b c f g h i} η θ := Triangle.map_exchange (triangle f h) (triangle f i)
    (triangle g h) (triangle g i) η θ
  pentagon f g h i := CatC.pentagon _ _ _
  triangle f g := CatC.triangle f.target g.source _ _

/-- A triangle of strings makes its long side a composite. -/
def compIso {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (V : Triangle f.val g.val h.val) : f ≫ g ≅ h :=
  isoMk ((triangle f g).mapIso V (Iso.refl _) (Iso.refl _))

end StringBicat

end FurtherProofs.CatC

end
