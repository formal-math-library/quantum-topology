import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.TensorMorita.Model
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.LabelledNerve
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellData
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringSpace

/-!
# Cells of data of strings in the space of strings

The objects, morphisms and composites that cell data supply become cells of the space of strings,
with their faces on the nose: composites of transformations, triangles and tetrahedra of composites
of functors, squares of horizontal composites and pairs of products. Only the identifications up
to paths, with identities and with the unit, are left to the classified spaces.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace Canon

open MultiSimplicialSpace

section Chains

variable {A B : Cat.{w, w}}

/-- A chain as a point of the nerve of the groupoid of chains. -/
def chainPoint {c : ℕ} (x : ComposableArrows A c) : (coreNerve'.{w}.obj (A, op ⦋c⦌)) _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨x⟩ : Core (ComposableArrows A c))

/-- An object of a category as a chain of length zero. -/
abbrev objPoint (x : A) : (coreNerve'.{w}.obj (A, op ⦋0⦌)) _⦋0⦌ :=
  chainPoint (ComposableArrows.mk₀ x)

/-- An arrow of a category as a chain of length one. -/
abbrev arrowPoint {x y : A} (u : x ⟶ y) : (coreNerve'.{w}.obj (A, op ⦋1⦌)) _⦋0⦌ :=
  chainPoint (ComposableArrows.mk₁ u)

/-- Functors and operators act on chains as on their points. -/
theorem coreNerve_map_chainPoint {c c' : ℕ} (F : A ⟶ B)
    (θ : (⦋c'⦌ : SimplexCategory) ⟶ ⦋c⦌) (x : ComposableArrows A c) :
    (coreNerve'.{w}.map (X := (A, op ⦋c⦌)) (Y := (B, op ⦋c'⦌)) (F, θ.op)).app (op ⦋0⦌)
        (chainPoint x) =
      chainPoint ((chainsFunctor' F θ).obj x) :=
  ComposableArrows.ext₀ rfl

theorem coreNerve_map_objPoint (F : A ⟶ B) (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : A) :
    (coreNerve'.{w}.map (X := (A, op ⦋0⦌)) (Y := (B, op ⦋0⦌)) (F, θ.op)).app (op ⦋0⦌) (objPoint x) =
      objPoint (F.toFunctor.obj x) :=
  (coreNerve_map_chainPoint F θ _).trans (congrArg chainPoint (ComposableArrows.ext₀ rfl))

/-- Arrows with equal ends that are equal give one point. -/
theorem arrowPoint_congr {x y x' y' : A} {u : x ⟶ y} {u' : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (h : HEq u u') : arrowPoint u = arrowPoint u' := by
  subst hx hy
  rw [eq_of_heq h]

theorem arrowPoint_eq_id {x y z : A} {u : x ⟶ y} (hx : x = z) (hy : y = z) (h : HEq u (𝟙 x)) :
    arrowPoint u = arrowPoint (𝟙 z) :=
  arrowPoint_congr hx hy (h.trans (by subst hx; rfl))

theorem coreNerve_map_arrowPoint (F : A ⟶ B) (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) (hθ : θ = 𝟙 _)
    {x y : A} (u : x ⟶ y) :
    (coreNerve'.{w}.map (X := (A, op ⦋1⦌)) (Y := (B, op ⦋1⦌)) (F, θ.op)).app (op ⦋0⦌)
        (arrowPoint u) =
      arrowPoint (F.toFunctor.map u) := by
  subst hθ
  exact (coreNerve_map_chainPoint F (𝟙 _) _).trans
    (congrArg chainPoint (ComposableArrows.ext₁ rfl rfl (by
      refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _)))
      rfl)))

/-- The ends of an arrow. -/
theorem coreNerve_map_arrowPoint_end (F : A ⟶ B) (i : Fin 2) {x y : A} (u : x ⟶ y) :
    (coreNerve'.{w}.map (X := (A, op ⦋1⦌)) (Y := (B, op ⦋0⦌))
      (F, (SimplexCategory.δ i).op)).app (op ⦋0⦌) (arrowPoint u) =
      objPoint (F.toFunctor.obj (![y, x] i)) :=
  (coreNerve_map_chainPoint F _ _).trans
    (congrArg chainPoint (ComposableArrows.ext₀ (by fin_cases i <;> rfl)))

/-- A degenerate arrow. -/
theorem coreNerve_map_objPoint_degenerate (F : A ⟶ B) (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌)
    (x : A) :
    (coreNerve'.{w}.map (X := (A, op ⦋0⦌)) (Y := (B, op ⦋1⦌)) (F, θ.op)).app (op ⦋0⦌) (objPoint x) =
      arrowPoint (𝟙 (F.toFunctor.obj x)) :=
  (coreNerve_map_chainPoint F θ _).trans
    (congrArg chainPoint (ComposableArrows.ext₁ rfl rfl (by
      refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _)))
      exact F.toFunctor.map_id x)))

/-- Two composable arrows of a category as a chain of length two. -/
abbrev pairPoint {x y z : A} (u : x ⟶ y) (v : y ⟶ z) : (coreNerve'.{w}.obj (A, op ⦋2⦌)) _⦋0⦌ :=
  chainPoint (ComposableArrows.mk₂ u v)

theorem coreNerve_map_pairPoint (F : A ⟶ B) {x y z : A} (u : x ⟶ y) (v : y ⟶ z) :
    (coreNerve'.{w}.map (X := (A, op ⦋2⦌)) (Y := (B, op ⦋2⦌))
      (F, (𝟙 (⦋2⦌ : SimplexCategory)).op)).app (op ⦋0⦌) (pairPoint u v) =
      pairPoint (F.toFunctor.map u) (F.toFunctor.map v) :=
  (coreNerve_map_chainPoint F (𝟙 _) _).trans
    (congrArg chainPoint (ComposableArrows.ext₂ rfl rfl rfl
      (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _))); rfl)
      (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _))); rfl)))

theorem coreNerve_map_objPoint_pair (F : A ⟶ B) (θ : (⦋2⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : A) :
    (coreNerve'.{w}.map (X := (A, op ⦋0⦌)) (Y := (B, op ⦋2⦌)) (F, θ.op)).app (op ⦋0⦌) (objPoint x) =
      pairPoint (𝟙 (F.toFunctor.obj x)) (𝟙 (F.toFunctor.obj x)) :=
  (coreNerve_map_chainPoint F θ _).trans
    (congrArg chainPoint (ComposableArrows.ext₂ rfl rfl rfl
      (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _)))
          exact F.toFunctor.map_id x)
      (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _)))
          exact F.toFunctor.map_id x)))

theorem pairPoint_eq_id {x y z w : A} {u : x ⟶ y} {v : y ⟶ z} (hx : x = w) (hy : y = w)
    (hz : z = w) (hu : HEq u (𝟙 x)) (hv : HEq v (𝟙 y)) :
    pairPoint u v = pairPoint (𝟙 w) (𝟙 w) := by
  subst hx hy hz
  rw [eq_of_heq hu, eq_of_heq hv]

theorem coreNerve_map_pairPoint_face (F : A ⟶ B) {x y z : A} (u : x ⟶ y) (v : y ⟶ z) :
    (coreNerve'.{w}.map (X := (A, op ⦋2⦌)) (Y := (B, op ⦋1⦌))
      (F, (SimplexCategory.δ 2).op)).app (op ⦋0⦌) (pairPoint u v) =
        arrowPoint (F.toFunctor.map u) ∧
    (coreNerve'.{w}.map (X := (A, op ⦋2⦌)) (Y := (B, op ⦋1⦌))
      (F, (SimplexCategory.δ 0).op)).app (op ⦋0⦌) (pairPoint u v) =
        arrowPoint (F.toFunctor.map v) ∧
    (coreNerve'.{w}.map (X := (A, op ⦋2⦌)) (Y := (B, op ⦋1⦌))
      (F, (SimplexCategory.δ 1).op)).app (op ⦋0⦌) (pairPoint u v) =
        arrowPoint (F.toFunctor.map (u ≫ v)) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    exact (coreNerve_map_chainPoint F _ _).trans (congrArg chainPoint
      (ComposableArrows.ext₁ rfl rfl
        (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _))); rfl)))

end Chains

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w})

/-- Restriction along maps in the three variables of the diagram. -/
abbrev restr {m m' a a' b b' : ℕ} (γ : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    P.cat m a b ⥤ P.cat m' a' b' :=
  (P.map (X := (SegalGamma.mk m, op ⦋a⦌, op ⦋b⦌)) (Y := (SegalGamma.mk m', op ⦋a'⦌, op ⦋b'⦌))
    (γ, f.op, g.op)).toFunctor

variable {P}

theorem restr_congr {m m' a a' b b' : ℕ} (γ : SegalGamma.mk m ⟶ SegalGamma.mk m')
    {f f' : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌} (hf : f = f')
    {g g' : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌} (hg : g = g') :
    P.restr γ f g = P.restr γ f' g' := by
  subst hf hg
  rfl

theorem restr_id {m a b : ℕ} : P.restr (𝟙 _) (𝟙 (⦋a⦌ : SimplexCategory)) (𝟙 (⦋b⦌ : SimplexCategory))
    = 𝟭 (P.cat m a b) :=
  congrArg Cat.Hom.toFunctor (P.map_id _)

theorem restr_zero_obj {m : ℕ} (f g : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : P.cat m 0 0) :
    (P.restr (𝟙 _) f g).obj x = x := by
  rw [restr_congr _ (Subsingleton.elim f (𝟙 _)) (Subsingleton.elim g (𝟙 _)), restr_id]
  rfl

theorem restr_comp {m m' m'' a a' a'' b b' b'' : ℕ} (γ : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (γ' : SegalGamma.mk m' ⟶ SegalGamma.mk m'') (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (f' : (⦋a''⦌ : SimplexCategory) ⟶ ⦋a'⦌) (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (g' : (⦋b''⦌ : SimplexCategory) ⟶ ⦋b'⦌) :
    P.restr γ f g ⋙ P.restr γ' f' g' = P.restr (γ ≫ γ') (f' ≫ f) (g' ≫ g) :=
  (congrArg Cat.Hom.toFunctor (P.map_comp _ _)).symm

theorem restrA_restrB {m a a' b b' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    P.restrA m f b ⋙ P.restrB m a' g = P.restrB m a g ⋙ P.restrA m f b' :=
  (restr_comp _ _ _ _ _ _).trans (((restr_congr _ (by simp) (by simp)).trans
    (restr_comp _ _ _ _ _ _).symm))

theorem map_heq {C D : Type w} [Category C] [Category D] (F : C ⥤ D) {x y x' y' : C} {u : x ⟶ y}
    {u' : x' ⟶ y'} (hx : x = x') (hy : y = y') (h : HEq u u') : HEq (F.map u) (F.map u') := by
  subst hx hy
  rw [eq_of_heq h]

theorem id_heq {C : Type w} [Category C] {x y : C} (h : x = y) : HEq (𝟙 x) (𝟙 y) := by
  subst h
  rfl

/-- A morphism of strings of length two is an identity when both edges are. -/
theorem heq_id_of_edges {C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}} (hC : IsStringColumn C)
    {x y : C.obj (op ⦋2⦌)} (e : x = y) (u : x ⟶ y)
    (h₂ : HEq ((restrictFunctor C (SimplexCategory.δ 2)).map u)
      (𝟙 ((restrictFunctor C (SimplexCategory.δ 2)).obj x)))
    (h₀ : HEq ((restrictFunctor C (SimplexCategory.δ 0)).map u)
      (𝟙 ((restrictFunctor C (SimplexCategory.δ 0)).obj x))) : HEq u (𝟙 x) := by
  subst e
  have e₂ : (SimplicialSpace.frontIncl 1 1 : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌) =
      SimplexCategory.δ 2 := by ext i; fin_cases i <;> rfl
  have e₀ : (SimplicialSpace.backIncl 1 1 : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌) =
      SimplexCategory.δ 0 := by ext i; fin_cases i <;> rfl
  refine heq_of_eq (hC.hom_ext u (𝟙 x) ?_ ?_)
  · rw [e₂, eq_of_heq h₂, CategoryTheory.Functor.map_id]
  · rw [e₀, eq_of_heq h₀, CategoryTheory.Functor.map_id]

theorem restr_point_obj {a b : ℕ} {m : ℕ} (f f' : (⦋a⦌ : SimplexCategory) ⟶ ⦋0⦌)
    (g g' : (⦋b⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : P.cat m 0 0) :
    (P.restr (𝟙 _) f g).obj x = (P.restr (𝟙 _) f' g').obj x := by
  rw [restr_congr _ (Subsingleton.elim f f') (Subsingleton.elim g g')]

theorem restr_edge_obj {m a : ℕ} (f : (⦋a⦌ : SimplexCategory) ⟶ ⦋a⦌) (hf : f = 𝟙 _)
    (g : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : P.cat m a 0) :
    (P.restr (𝟙 _) f g).obj x = x := by
  rw [restr_congr _ hf (Subsingleton.elim g (𝟙 _)), restr_id]
  rfl

end TensorMoritaDiagram

open TensorMoritaDiagram

namespace TensorMoritaCellData

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} (d : TensorMoritaCellData k P)

attribute [local instance] BimoduleCategory.regular

/-- The object of a finite tensor category in the space of strings. -/
abbrev objCell (C : FiniteTensorCat.{w, w, w + 1} k) : (P.stringSpace.level 1).Object :=
  objPoint (d.obj C)

/-- The 1-morphism of a finite bimodule category in the space of strings. -/
def bimoduleCell {C D : FiniteTensorCat.{w, w, w + 1} k}
    (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    (Hom (d.objCell C) (d.objCell D)).Object :=
  ⟨objPoint (d.bimodule M), (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨(coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.bimodule_source M)).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_zero_obj _ _ _))))),
      (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.bimodule_target M)).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_zero_obj _ _ _)))))⟩⟩

/-- The 2-morphism of a bimodule functor in the space of strings. -/
def functorCell {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    (Hom (d.bimoduleCell M) (d.bimoduleCell N)).Object :=
  ⟨⟨objPoint ((d.functor M N).obj F), (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.functor_left F)).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_point_obj _ _ _ _ _))))),
        (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.functor_right F)).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_point_obj _ _ _ _ _)))))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_objPoint _ _ _).trans
          ((congrArg objPoint (d.functor_source F)).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_edge_obj _ rfl _ _)))))),
        Subtype.ext ((coreNerve_map_objPoint _ _ _).trans
            ((congrArg objPoint (d.functor_target F)).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_edge_obj _ rfl _ _))))))⟩⟩

/-- The 3-morphism of a bimodule transformation in the space of strings. -/
def transformationCell {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (η : F ⟶ G) :
    (Hom (d.functorCell F) (d.functorCell G)).Object :=
  ⟨⟨⟨arrowPoint ((d.functor M N).map η), (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨(coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id ((d.functor_left F).trans (restr_point_obj _ _ _ _ _))
              ((d.functor_left G).trans (restr_point_obj _ _ _ _ _))
              (d.functor_fixesEnds η 1).1).trans
                (coreNerve_map_objPoint_degenerate _ _ _).symm),
          (coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id ((d.functor_right F).trans (restr_point_obj _ _ _ _ _))
              ((d.functor_right G).trans (restr_point_obj _ _ _ _ _))
              (d.functor_fixesEnds η 0).1).trans
                (coreNerve_map_objPoint_degenerate _ _ _).symm)⟩⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id ((d.functor_source F).trans (restr_edge_obj _ rfl _ _).symm)
              ((d.functor_source G).trans (restr_edge_obj _ rfl _ _).symm)
              (d.functor_fixesEnds η 1).2).trans
                (coreNerve_map_objPoint_degenerate _ _ _).symm)),
          Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id ((d.functor_target F).trans (restr_edge_obj _ rfl _ _).symm)
              ((d.functor_target G).trans (restr_edge_obj _ rfl _ _).symm)
              (d.functor_fixesEnds η 0).2).trans
                (coreNerve_map_objPoint_degenerate _ _ _).symm))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_arrowPoint_end _ 1 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl))))),
        Subtype.ext (Subtype.ext ((coreNerve_map_arrowPoint_end _ 0 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl)))))⟩⟩

/-- The cells of the data in the space of strings. -/
def cells : TensorMoritaCells k P.stringSpace :=
  ⟨d.objCell, d.bimoduleCell, d.functorCell, d.transformationCell⟩

/-- The triangle of a composite of two bimodule functors in the space of strings. -/
def compCell {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier) :
    (Hom (d.objCell C) (d.objCell D)).Simplices 2 :=
  ⟨objPoint (d.comp F G), (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨(coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.comp_faces F G).2.2.2.1).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_point_obj _ _ _ _ _))))),
      (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.comp_faces F G).2.2.2.2).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_point_obj _ _ _ _ _)))))⟩⟩

theorem isComposite_compCell {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier) :
    IsComposite (d.functorCell F) (d.functorCell G) (d.functorCell (F.comp G))
      (d.compCell F G) :=
  ⟨Subtype.ext ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.comp_faces F G).1)),
    Subtype.ext ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.comp_faces F G).2.1)),
    Subtype.ext ((coreNerve_map_objPoint _ _ _).trans
      (congrArg objPoint (d.comp_faces F G).2.2.1))⟩

theorem exists_comp_assoc {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N R S : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier)
    (H : BimoduleFunctor k C.carrier D.carrier R.carrier S.carrier) :
    ∃ τ : (Hom (d.objCell C) (d.objCell D)).Simplices 3,
      face 3 τ = d.compCell F G ∧ face 0 τ = d.compCell G H ∧
        face 2 τ = d.compCell F (G.comp H) ∧ face 1 τ = d.compCell (F.comp G) H := by
  obtain ⟨τ, h₃, h₀, h₂, h₁, hl, hr⟩ := d.comp_assoc F G H
  exact ⟨⟨objPoint τ, (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint hl).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_point_obj _ _ _ _ _))))),
        (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint hr).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_point_obj _ _ _ _ _)))))⟩⟩,
    Subtype.ext ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint h₃)),
    Subtype.ext ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint h₀)),
    Subtype.ext ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint h₂)),
    Subtype.ext ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint h₁))⟩

/-- A transformation of composites fixes the ends. -/
theorem heq_id_comp (h : P.IsStringDiagram) {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F F' : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {G G' : BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier} {η : F ⟶ F'} {θ : G ⟶ G'}
    {u : d.comp F G ⟶ d.comp F' G'}
    (h₂ : HEq ((P.restrB 1 1 (SimplexCategory.δ 2)).map u) ((d.functor M N).map η))
    (h₀ : HEq ((P.restrB 1 1 (SimplexCategory.δ 0)).map u) ((d.functor N R).map θ)) (i : Fin 2) :
    HEq ((P.restrA 1 (SimplexCategory.δ i) 2).map u)
      (𝟙 ((P.restrA 1 (SimplexCategory.δ i) 2).obj (d.comp F G))) := by
  have key : ∀ {A B : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {f f' : BimoduleFunctor k C.carrier D.carrier A.carrier B.carrier} (ε : f ⟶ f') (j : Fin 3)
      (_ : (P.restrB 1 1 (SimplexCategory.δ j)).obj (d.comp F G) = (d.functor A B).obj f)
      (_ : (P.restrB 1 1 (SimplexCategory.δ j)).obj (d.comp F' G') = (d.functor A B).obj f')
      (_ : HEq ((P.restrB 1 1 (SimplexCategory.δ j)).map u) ((d.functor A B).map ε)),
      HEq ((P.restrB 1 0 (SimplexCategory.δ j)).map
          ((P.restrA 1 (SimplexCategory.δ i) 2).map u))
        (𝟙 ((P.restrB 1 0 (SimplexCategory.δ j)).obj
          ((P.restrA 1 (SimplexCategory.δ i) 2).obj (d.comp F G)))) := by
    intro A B f f' ε j hf hf' hu
    have e := restrA_restrB (P := P) (m := 1) (SimplexCategory.δ i) (SimplexCategory.δ j)
    refine (Functor.hcongr_hom e u).trans ((map_heq (P.restrA 1 (SimplexCategory.δ i) 1) hf hf'
      hu).trans ((d.functor_fixesEnds ε i).1.trans ?_))
    exact id_heq ((congrArg _ hf).symm.trans (Functor.congr_obj e _).symm)
  refine heq_id_of_edges (h.isStringColumn _ _) ?_ _ (key η 2 (d.comp_faces F G).1
    (d.comp_faces F' G').1 h₂) (key θ 0 (d.comp_faces F G).2.1 (d.comp_faces F' G').2.1 h₀)
  fin_cases i
  · exact (d.comp_faces F G).2.2.2.2.trans (d.comp_faces F' G').2.2.2.2.symm
  · exact (d.comp_faces F G).2.2.2.1.trans (d.comp_faces F' G').2.2.2.1.symm

/-- Transformations compose along a bimodule category in the space of strings. -/
theorem exists_whiskerCell (h : P.IsStringDiagram) {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F F' : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {G G' : BimoduleFunctor k C.carrier D.carrier N.carrier R.carrier} (η : F ⟶ F') (θ : G ⟶ G')
    (ζ : F.comp G ⟶ F'.comp G') (hζ : ∀ m : M.carrier, ζ.toNatTrans.app m =
      G.toFunctor.map (η.toNatTrans.app m) ≫ θ.toNatTrans.app (F'.toFunctor.obj m)) :
    ∃ (ω : (Hom (d.compCell F G) (d.compCell F' G')).Object),
      mapCell₁ (faceMap _ 2) ω.1 = cell (d.transformationCell η) ∧
        mapCell₁ (faceMap _ 0) ω.1 = cell (d.transformationCell θ) ∧
        mapCell₁ (faceMap _ 1) ω.1 = cell (d.transformationCell ζ) := by
  obtain ⟨u, h₂, h₀, h₁⟩ := d.exists_whisker η θ ζ hζ
  refine ⟨⟨⟨arrowPoint u, (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(coreNerve_map_arrowPoint _ _ rfl _).trans
          ((arrowPoint_eq_id ((d.comp_faces F G).2.2.2.1.trans (restr_point_obj _ _ _ _ _))
            ((d.comp_faces F' G').2.2.2.1.trans (restr_point_obj _ _ _ _ _))
            (d.heq_id_comp h h₂ h₀ 1)).trans (coreNerve_map_objPoint_degenerate _ _ _).symm),
        (coreNerve_map_arrowPoint _ _ rfl _).trans
          ((arrowPoint_eq_id ((d.comp_faces F G).2.2.2.2.trans (restr_point_obj _ _ _ _ _))
            ((d.comp_faces F' G').2.2.2.2.trans (restr_point_obj _ _ _ _ _))
            (d.heq_id_comp h h₂ h₀ 0)).trans (coreNerve_map_objPoint_degenerate _ _ _).symm)⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_arrowPoint_end _ 1 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl)))),
        Subtype.ext ((coreNerve_map_arrowPoint_end _ 0 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl))))⟩⟩, ?_, ?_, ?_⟩
  · exact Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.comp_faces F G).1 (d.comp_faces F' G').1 h₂))
  · exact Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.comp_faces F G).2.1 (d.comp_faces F' G').2.1 h₀))
  · exact Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.comp_faces F G).2.2.1 (d.comp_faces F' G').2.2.1 h₁))

/-- The identity transformation is the identity 3-morphism. -/
theorem transformationCell_id {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    d.transformationCell (𝟙 F) = identity (d.functorCell F) :=
  Subtype.ext (Subtype.ext (Subtype.ext ((arrowPoint_congr rfl rfl
    (heq_of_eq ((d.functor M N).map_id F))).trans
      (((coreNerve_map_objPoint_degenerate _ _ _).trans (congrArg (fun x ↦ arrowPoint (𝟙 x))
        (Functor.congr_obj restr_id _))).symm))))

/-- The chain of two composable transformations in the space of strings. -/
def transformationPairCell {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F G H : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (η : F ⟶ G) (θ : G ⟶ H) :
    (Hom (d.bimoduleCell M) (d.bimoduleCell N)).Simplices 2 :=
  let u := (d.functor M N).map η
  let v := (d.functor M N).map θ
  ⟨⟨pairPoint u v, (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(coreNerve_map_pairPoint _ u v).trans
          ((pairPoint_eq_id ((d.functor_left F).trans (restr_point_obj _ _ _ _ _))
            ((d.functor_left G).trans (restr_point_obj _ _ _ _ _))
            ((d.functor_left H).trans (restr_point_obj _ _ _ _ _))
            (d.functor_fixesEnds η 1).1 (d.functor_fixesEnds θ 1).1).trans
              (coreNerve_map_objPoint_pair _ _ _).symm),
        (coreNerve_map_pairPoint _ u v).trans
          ((pairPoint_eq_id ((d.functor_right F).trans (restr_point_obj _ _ _ _ _))
            ((d.functor_right G).trans (restr_point_obj _ _ _ _ _))
            ((d.functor_right H).trans (restr_point_obj _ _ _ _ _))
            (d.functor_fixesEnds η 0).1 (d.functor_fixesEnds θ 0).1).trans
              (coreNerve_map_objPoint_pair _ _ _).symm)⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_pairPoint _ u v).trans
          ((pairPoint_eq_id ((d.functor_source F).trans (restr_edge_obj _ rfl _ _).symm)
            ((d.functor_source G).trans (restr_edge_obj _ rfl _ _).symm)
            ((d.functor_source H).trans (restr_edge_obj _ rfl _ _).symm)
            (d.functor_fixesEnds η 1).2 (d.functor_fixesEnds θ 1).2).trans
              (coreNerve_map_objPoint_pair _ _ _).symm)),
        Subtype.ext ((coreNerve_map_pairPoint _ u v).trans
          ((pairPoint_eq_id ((d.functor_target F).trans (restr_edge_obj _ rfl _ _).symm)
            ((d.functor_target G).trans (restr_edge_obj _ rfl _ _).symm)
            ((d.functor_target H).trans (restr_edge_obj _ rfl _ _).symm)
            (d.functor_fixesEnds η 0).2 (d.functor_fixesEnds θ 0).2).trans
              (coreNerve_map_objPoint_pair _ _ _).symm))⟩⟩

/-- Composites of transformations are composites of 3-morphisms. -/
theorem isComposite_transformationPairCell {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F G H : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (η : F ⟶ G) (θ : G ⟶ H) :
    IsComposite (d.transformationCell η) (d.transformationCell θ) (d.transformationCell (η ≫ θ))
      (d.transformationPairCell η θ) := by
  let u := (d.functor M N).map η
  let v := (d.functor M N).map θ
  refine ⟨?_, ?_, ?_⟩
  · exact Subtype.ext (Subtype.ext ((coreNerve_map_pairPoint_face _ u v).1.trans
      (arrowPoint_congr (Functor.congr_obj restr_id _) (Functor.congr_obj restr_id _)
        (Functor.hcongr_hom restr_id u))))
  · exact Subtype.ext (Subtype.ext ((coreNerve_map_pairPoint_face _ u v).2.1.trans
      (arrowPoint_congr (Functor.congr_obj restr_id _) (Functor.congr_obj restr_id _)
        (Functor.hcongr_hom restr_id v))))
  · exact Subtype.ext (Subtype.ext ((coreNerve_map_pairPoint_face _ u v).2.2.trans
      ((arrowPoint_congr (Functor.congr_obj restr_id _) (Functor.congr_obj restr_id _)
        (Functor.hcongr_hom restr_id (u ≫ v))).trans
          (congrArg arrowPoint ((d.functor M N).map_comp η θ).symm))))

/-- The triangle of a relative tensor product in the space of strings. -/
def bimoduleCompCell {C D E : FiniteTensorCat.{w, w, w + 1} k}
    {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
    {R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
    (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier)
    (hB : B.toBalancedFunctor.IsRelativeTensor) : (P.stringSpace.level 1).Simplices 2 :=
  objPoint (d.bimoduleComp B hB)

theorem isComposite_bimoduleCompCell {C D E : FiniteTensorCat.{w, w, w + 1} k}
    {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
    {R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
    (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier)
    (hB : B.toBalancedFunctor.IsRelativeTensor) :
    IsComposite (d.bimoduleCell M) (d.bimoduleCell N) (d.bimoduleCell R)
      (d.bimoduleCompCell B hB) :=
  ⟨(coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.bimoduleComp_faces B hB).1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.bimoduleComp_faces B hB).2.1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.bimoduleComp_faces B hB).2.2)⟩

section Horizontal

variable {C D E : FiniteTensorCat.{w, w, w + 1} k}
  {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
  {N N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
  {R R' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
  {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
  {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier R'.carrier}

/-- The square of a horizontal composite of bimodule functors in the space of strings. -/
def horizontalCell {F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
    {G : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
    {H : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier}
    (h : BimoduleFunctor.HorizontalComposite B B' F G H) :
    (Hom (d.bimoduleCompCell B h.source_isRelativeTensor)
      (d.bimoduleCompCell B' h.target_isRelativeTensor)).Object :=
  ⟨objPoint (d.horizontal h), (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨(coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.horizontal_faces h).1).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_edge_obj _ rfl _ _))))),
      (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.horizontal_faces h).2.1).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_edge_obj _ rfl _ _)))))⟩⟩

theorem faces_horizontalCell {F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
    {G : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
    {H : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier}
    (h : BimoduleFunctor.HorizontalComposite B B' F G H) :
    mapCell₁ (faceMap _ 2) (d.horizontalCell h).1 = cell (d.functorCell F) ∧
      mapCell₁ (faceMap _ 0) (d.horizontalCell h).1 = cell (d.functorCell G) ∧
      mapCell₁ (faceMap _ 1) (d.horizontalCell h).1 = cell (d.functorCell H) :=
  ⟨(coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.horizontal_faces h).2.2.1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.horizontal_faces h).2.2.2.1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.horizontal_faces h).2.2.2.2)⟩

/-- Transformations compose along objects in the space of strings. -/
theorem exists_horizontalTransformationCell
    {F F₁ : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
    {G G₁ : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
    {H H₁ : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier}
    (h : BimoduleFunctor.HorizontalComposite B B' F G H)
    (h₁ : BimoduleFunctor.HorizontalComposite B B' F₁ G₁ H₁)
    (η : F ⟶ F₁) (θ : G ⟶ G₁) (ζ : H ⟶ H₁) (hζ : h.IsHorizontalTransformation h₁ η θ ζ) :
    ∃ ω : (Hom (d.horizontalCell h) (d.horizontalCell h₁)).Object,
      mapCell₂ (faceMap _ 2) (cell ω) = cell₃ (d.transformationCell η) ∧
        mapCell₂ (faceMap _ 0) (cell ω) = cell₃ (d.transformationCell θ) ∧
        mapCell₂ (faceMap _ 1) (cell ω) = cell₃ (d.transformationCell ζ) := by
  obtain ⟨u, e₂, e₀, e₁, hu⟩ := d.exists_horizontal_hom h h₁ η θ ζ hζ
  refine ⟨⟨⟨arrowPoint u, (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(coreNerve_map_arrowPoint _ _ rfl _).trans
          ((arrowPoint_eq_id ((d.horizontal_faces h).1.trans (restr_edge_obj _ rfl _ _).symm)
            ((d.horizontal_faces h₁).1.trans (restr_edge_obj _ rfl _ _).symm) (hu 1)).trans
              (coreNerve_map_objPoint_degenerate _ _ _).symm),
        (coreNerve_map_arrowPoint _ _ rfl _).trans
          ((arrowPoint_eq_id ((d.horizontal_faces h).2.1.trans (restr_edge_obj _ rfl _ _).symm)
            ((d.horizontal_faces h₁).2.1.trans (restr_edge_obj _ rfl _ _).symm) (hu 0)).trans
              (coreNerve_map_objPoint_degenerate _ _ _).symm)⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_arrowPoint_end _ 1 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl)))),
        Subtype.ext ((coreNerve_map_arrowPoint_end _ 0 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl))))⟩⟩, ?_, ?_, ?_⟩
  · exact (coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.horizontal_faces h).2.2.1 (d.horizontal_faces h₁).2.2.1 e₂)
  · exact (coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.horizontal_faces h).2.2.2.1 (d.horizontal_faces h₁).2.2.2.1 e₀)
  · exact (coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.horizontal_faces h).2.2.2.2 (d.horizontal_faces h₁).2.2.2.2 e₁)

end Horizontal

section Product

/-- The pair of a Deligne product of finite tensor categories in the space of strings. -/
def objProdCell {C C' Q : FiniteTensorCat.{w, w, w + 1} k}
    (e : FiniteTensorCat.ExternalProduct C C' Q) : (P.stringSpace.level 2).Object :=
  objPoint (d.objProd e)

theorem faces_objProdCell {C C' Q : FiniteTensorCat.{w, w, w + 1} k}
    (e : FiniteTensorCat.ExternalProduct C C' Q) :
    Object.map P.stringSpace.pairFst (d.objProdCell e) = d.objCell C ∧
      Object.map P.stringSpace.pairSnd (d.objProdCell e) = d.objCell C' ∧
      Object.map P.stringSpace.pairMul (d.objProdCell e) = d.objCell Q :=
  ⟨(coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.objProd_faces e).1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.objProd_faces e).2.1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.objProd_faces e).2.2)⟩

variable {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
  {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
  {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
  {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
  {R S : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier}
  {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
  {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}

/-- The pair of a Deligne product of bimodule categories in the space of strings. -/
def bimoduleProdCell (e : FiniteBimoduleCat.ExternalProduct eC eD M M' R) :
    (Hom (d.objProdCell eC) (d.objProdCell eD)).Object :=
  ⟨objPoint (d.bimoduleProd e), (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨(coreNerve_map_objPoint _ _ _).trans
        ((congrArg objPoint (d.bimoduleProd_faces e).2.2.2.1).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_zero_obj _ _ _))))),
      (coreNerve_map_objPoint _ _ _).trans
          ((congrArg objPoint (d.bimoduleProd_faces e).2.2.2.2).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_zero_obj _ _ _)))))⟩⟩

theorem faces_bimoduleProdCell (e : FiniteBimoduleCat.ExternalProduct eC eD M M' R) :
    mapCell₁ P.stringSpace.pairFst (d.bimoduleProdCell e).1 = (d.bimoduleCell M).1 ∧
      mapCell₁ P.stringSpace.pairSnd (d.bimoduleProdCell e).1 = (d.bimoduleCell M').1 ∧
      mapCell₁ P.stringSpace.pairMul (d.bimoduleProdCell e).1 = (d.bimoduleCell R).1 :=
  ⟨(coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.bimoduleProd_faces e).1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.bimoduleProd_faces e).2.1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.bimoduleProd_faces e).2.2.1)⟩

variable {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
  {F' G' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
  {H K : BimoduleFunctor k Q.carrier Q'.carrier R.carrier S.carrier}

/-- The pair of a Deligne product of bimodule functors in the space of strings. -/
def functorProdCell (h : BimoduleFunctor.ExternalProduct eM eN F F' H) :
    (Hom (d.bimoduleProdCell eM) (d.bimoduleProdCell eN)).Object :=
  ⟨⟨objPoint (d.functorProd h), (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint
            (d.functorProd_faces h).2.2.2.2.2.1).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_point_obj _ _ _ _ _))))),
        (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint
            (d.functorProd_faces h).2.2.2.2.2.2).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_point_obj _ _ _ _ _)))))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint
            (d.functorProd_faces h).2.2.2.1).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_edge_obj _ rfl _ _)))))),
        Subtype.ext ((coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint
            (d.functorProd_faces h).2.2.2.2.1).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_edge_obj _ rfl _ _))))))⟩⟩

theorem faces_functorProdCell (h : BimoduleFunctor.ExternalProduct eM eN F F' H) :
    mapCell₂ P.stringSpace.pairFst (cell (d.functorProdCell h)) = cell (d.functorCell F) ∧
      mapCell₂ P.stringSpace.pairSnd (cell (d.functorProdCell h)) = cell (d.functorCell F') ∧
      mapCell₂ P.stringSpace.pairMul (cell (d.functorProdCell h)) = cell (d.functorCell H) :=
  ⟨(coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.functorProd_faces h).1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.functorProd_faces h).2.1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.functorProd_faces h).2.2.1)⟩

/-- The 3-morphism between two products given by a morphism of strings fixing all ends. -/
def prodTransformationCell (h : BimoduleFunctor.ExternalProduct eM eN F F' H)
    (h' : BimoduleFunctor.ExternalProduct eM eN G G' K) (u : d.functorProd h ⟶ d.functorProd h')
    (hu : ∀ i : Fin 2,
      HEq ((P.restrA 2 (SimplexCategory.δ i) 1).map u)
        (𝟙 ((P.restrA 2 (SimplexCategory.δ i) 1).obj (d.functorProd h))) ∧
      HEq ((P.restrB 2 1 (SimplexCategory.δ i)).map u)
        (𝟙 ((P.restrB 2 1 (SimplexCategory.δ i)).obj (d.functorProd h)))) :
    (Hom (d.functorProdCell h) (d.functorProdCell h')).Object :=
  ⟨⟨⟨arrowPoint u, (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨(coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id
              ((d.functorProd_faces h).2.2.2.2.2.1.trans (restr_point_obj _ _ _ _ _))
              ((d.functorProd_faces h').2.2.2.2.2.1.trans (restr_point_obj _ _ _ _ _))
              (hu 1).1).trans (coreNerve_map_objPoint_degenerate _ _ _).symm),
          (coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id
              ((d.functorProd_faces h).2.2.2.2.2.2.trans (restr_point_obj _ _ _ _ _))
              ((d.functorProd_faces h').2.2.2.2.2.2.trans (restr_point_obj _ _ _ _ _))
              (hu 0).1).trans (coreNerve_map_objPoint_degenerate _ _ _).symm)⟩⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id
              ((d.functorProd_faces h).2.2.2.1.trans (restr_edge_obj _ rfl _ _).symm)
              ((d.functorProd_faces h').2.2.2.1.trans (restr_edge_obj _ rfl _ _).symm)
              (hu 1).2).trans (coreNerve_map_objPoint_degenerate _ _ _).symm)),
          Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id
              ((d.functorProd_faces h).2.2.2.2.1.trans (restr_edge_obj _ rfl _ _).symm)
              ((d.functorProd_faces h').2.2.2.2.1.trans (restr_edge_obj _ rfl _ _).symm)
              (hu 0).2).trans (coreNerve_map_objPoint_degenerate _ _ _).symm))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_arrowPoint_end _ 1 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl))))),
        Subtype.ext (Subtype.ext ((coreNerve_map_arrowPoint_end _ 0 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl)))))⟩⟩

/-- Products of transformations in the space of strings. -/
theorem exists_externalTransformationCell (h : BimoduleFunctor.ExternalProduct eM eN F F' H)
    (h' : BimoduleFunctor.ExternalProduct eM eN G G' K) (η : F ⟶ G) (η' : F' ⟶ G') (ζ : H ⟶ K)
    (hζ : h.IsExternalTransformation h' η η' ζ) :
    ∃ ω : (Hom (d.functorProdCell h) (d.functorProdCell h')).Object,
      mapCell₃ P.stringSpace.pairFst (cell₃ ω) = cell₃ (d.transformationCell η) ∧
        mapCell₃ P.stringSpace.pairSnd (cell₃ ω) = cell₃ (d.transformationCell η') ∧
        mapCell₃ P.stringSpace.pairMul (cell₃ ω) = cell₃ (d.transformationCell ζ) := by
  obtain ⟨u, e₁, e₂, e₃, hu⟩ := d.exists_prod_hom h h' η η' ζ hζ
  refine ⟨d.prodTransformationCell h h' u hu, ?_, ?_, ?_⟩
  · exact (coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.functorProd_faces h).1 (d.functorProd_faces h').1 e₁)
  · exact (coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.functorProd_faces h).2.1 (d.functorProd_faces h').2.1 e₂)
  · exact (coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.functorProd_faces h).2.2.1 (d.functorProd_faces h').2.2.1 e₃)

end Product

end TensorMoritaCellData

end Canon
