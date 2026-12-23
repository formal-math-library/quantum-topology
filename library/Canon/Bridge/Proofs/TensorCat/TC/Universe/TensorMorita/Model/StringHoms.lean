import Canon.Bridge.Proofs.TensorCat.TC.Universe.SegalSpace.HomNerveFibres
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.DataCells
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringFibration

/-!
# Cells exhaust the spaces of morphisms of strings

The spaces of strings and their iterated spaces of morphisms have charts in nerves of groupoids of
chains. In them every 2-morphism between bimodule categories is joined to a bimodule functor, and
the 3-morphisms between two of these form a discrete space, that of the transformations.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

open CategoryTheory Simplicial Opposite Limits
open BraidedDualizability.BrTensModel.Universe

namespace Canon

open MultiSimplicialSpace GroupoidNerve

attribute [local instance] BimoduleCategory.regular

/-- The nerve of chains on functors and operators. -/
theorem coreNerve_map_eq {A B : Cat.{w, w}} {a b : SimplexCategory} (F : A ⟶ B) (θ : b ⟶ a) :
    coreNerve'.{w}.map (X := (A, op a)) (Y := (B, op b)) (F, θ.op) = nerveMap
        (chainsFunctor' F θ).core :=
  rfl

/-- The object of a point of chains of length zero. -/
abbrev pointObj {A : Cat.{w, w}} (v : (coreNerve'.{w}.obj (A, op ⦋0⦌)) _⦋0⦌) : A :=
  ((v : ComposableArrows (Core (ComposableArrows A 0)) 0).obj 0).of.obj 0

/-- Every point of chains of length zero is that of an object. -/
theorem objPoint_pointObj {A : Cat.{w, w}} (v : (coreNerve'.{w}.obj (A, op ⦋0⦌)) _⦋0⦌) :
    objPoint (pointObj v) = v :=
  ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w})

/-- The chart of the space of strings in nerves of groupoids of chains. -/
def stringChart : NerveChart (P.stringSpace.level 1) where
  chains j := Cat.of
    (Core (ComposableArrows (P.obj (SegalGamma.mk 1, op (j 0), op (j 1))) (j 2).len))
  isGroupoid _ := inferInstanceAs (IsGroupoid (Core _))
  incl _ := 𝟙 _
  injective _ _ _ _ h := h
  restrict {j j'} f :=
    (chainsFunctor' (P.map (X := (SegalGamma.mk 1, op (j 0), op (j 1)))
      (Y := (SegalGamma.mk 1, op (j' 0), op (j' 1))) (𝟙 _, (f 0).op, (f 1).op)) (f 2)).core
  natural f := (Category.comp_id _).trans (((P.stringSpace_level_map 1 f).trans
    (coreNerve_map_eq _ _)).trans (Category.id_comp _).symm)
  Fixed _ {_ _} _ := True
  fixed_edge _ _ := trivial
  fixed_comp _ _ _ := trivial
  fixed_inv _ _ := trivial
  exists_edge _ _ σ _ _ := ⟨σ, rfl⟩

end TensorMoritaDiagram

open TensorMoritaDiagram

namespace TensorMoritaCellData

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} (d : TensorMoritaCellData k P)
  {C D : FiniteTensorCat.{w, w, w + 1} k}

/-- A 1-morphism between the objects of two tensor categories in the space of strings is an edge
between them. -/
theorem restrA_pointObj_hom (v : (Hom (d.objCell C) (d.objCell D)).Object) (i : Fin 2) :
    (P.restrA 1 (SimplexCategory.δ i) 0).obj (pointObj (A := P.cat 1 1 0) v.1) =
      d.obj (![D, C] i) := by
  have key : ∀ {i : Fin 2} {z : FiniteTensorCat.{w, w, w + 1} k},
      (coreNerve'.{w}.map (X := (P.cat 1 1 0, op ⦋0⦌)) (Y := (P.cat 1 0 0, op ⦋0⦌))
        ((P.restrA 1 (SimplexCategory.δ i) 0).toCatHom, 𝟙 _)).app (op ⦋0⦌) v.1 =
        objectSimplex (d.objCell z) (MultiSimplex.zero 2) →
      (P.restrA 1 (SimplexCategory.δ i) 0).obj (pointObj (A := P.cat 1 1 0) v.1) = d.obj z :=
    fun h ↦ (congrArg (pointObj (A := P.cat 1 0 0)) h).trans (restr_zero_obj _ _ _)
  have h := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.2
  fin_cases i
  exacts [key h.2, key h.1]

variable {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}

/-- A 2-morphism between the 1-morphisms of two bimodule categories in the space of strings is a
string between them fixing the ends. -/
theorem restrB_pointObj_hom (v : (Hom (d.bimoduleCell M) (d.bimoduleCell N)).Object) (i : Fin 2) :
    (P.restrB 1 1 (SimplexCategory.δ i)).obj (pointObj (A := P.cat 1 1 1) v.1.1) =
      d.bimodule (![N, M] i) := by
  have key : ∀ {i : Fin 2} {z : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier},
      (coreNerve'.{w}.map (X := (P.cat 1 1 1, op ⦋0⦌)) (Y := (P.cat 1 1 0, op ⦋0⦌))
        ((P.restrB 1 1 (SimplexCategory.δ i)).toCatHom, 𝟙 _)).app (op ⦋0⦌) v.1.1 =
        (objectSimplex (d.bimoduleCell z) (MultiSimplex.zero 1)).1 →
      (P.restrB 1 1 (SimplexCategory.δ i)).obj (pointObj (A := P.cat 1 1 1) v.1.1) = d.bimodule z :=
    fun h ↦ (congrArg (pointObj (A := P.cat 1 1 0)) h).trans (restr_edge_obj _ rfl _ _)
  have h := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.2
  fin_cases i
  exacts [key (congrArg Subtype.val h.2), key (congrArg Subtype.val h.1)]

theorem restrA_pointObj_hom₂ (v : (Hom (d.bimoduleCell M) (d.bimoduleCell N)).Object) (i : Fin 2) :
    (P.restrA 1 (SimplexCategory.δ i) 1).obj (pointObj (A := P.cat 1 1 1) v.1.1) =
      (P.restrB 1 0 (SimplexCategory.σ 0)).obj (d.obj (![D, C] i)) := by
  have key : ∀ {i : Fin 2} {z : FiniteTensorCat.{w, w, w + 1} k},
      (coreNerve'.{w}.map (X := (P.cat 1 1 1, op ⦋0⦌)) (Y := (P.cat 1 0 1, op ⦋0⦌))
        ((P.restrA 1 (SimplexCategory.δ i) 1).toCatHom, 𝟙 _)).app (op ⦋0⦌) v.1.1 =
        objectSimplex (d.objCell z) ((MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)) →
      (P.restrA 1 (SimplexCategory.δ i) 1).obj (pointObj (A := P.cat 1 1 1) v.1.1) =
        (P.restrB 1 0 (SimplexCategory.σ 0)).obj (d.obj z) :=
    fun h ↦ (congrArg (pointObj (A := P.cat 1 0 1)) h).trans (restr_point_obj _ _ _ _ _)
  have h := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.1.2
  fin_cases i
  exacts [key h.2, key h.1]

variable (M N) in
/-- Every 2-morphism between two bimodule categories in the space of strings is in the component
of a bimodule functor. -/
theorem surjective_π₀_functorCell :
    Function.Surjective fun F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier ↦
      SSet.π₀.mk (d.functorCell F) := by
  intro c
  obtain ⟨v, rfl⟩ := c.mk_surjective
  let f : P.cat 1 1 1 := pointObj v.1.1
  obtain ⟨F, e, he⟩ := d.exists_functor (M := M) (N := N) f (d.restrB_pointObj_hom v 1)
    (d.restrB_pointObj_hom v 0) (d.restrA_pointObj_hom₂ v 1) (d.restrA_pointObj_hom₂ v 0)
  refine ⟨F, ?_⟩
  let K := (P.stringChart.hom (d.objCell C) (d.objCell D)).hom (d.bimoduleCell M) (d.bimoduleCell N)
  let u : (⟨ComposableArrows.mk₀ f⟩ : Core (ComposableArrows (P.cat 1 1 1) 0)) ⟶
      ⟨ComposableArrows.mk₀ ((d.functor M N).obj F)⟩ :=
    (Core.isoMk (ComposableArrows.isoMk₀ e)).hom
  have hu : K.Fixed (MultiSimplex.zero 1) u := by
    refine ⟨⟨trivial, fun i ↦ isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)⟩,
      fun i ↦ isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)⟩ <;>
      obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) a 0
    · exact isEqToHom_of_heq_id (((by fin_cases i; exacts [d.functor_right F, d.functor_left F] :
          (P.restrA 1 (SimplexCategory.δ i) 1).obj ((d.functor M N).obj F) = _)).trans
        (d.restrA_pointObj_hom₂ v i).symm) (he i).1
    · exact isEqToHom_of_heq_id (((by fin_cases i; exacts [d.functor_target F, d.functor_source F] :
          (P.restrB 1 1 (SimplexCategory.δ i)).obj ((d.functor M N).obj F) = _)).trans
        (d.restrB_pointObj_hom v i).symm) (he i).2
  obtain ⟨α, hα⟩ := K.exists_edge (MultiSimplex.zero 1) v (ComposableArrows.mk₁ u)
    (Or.inl (congrArg Core.mk (ComposableArrows.ext₀ rfl))) hu
  refine (SSet.π₀.sound (SSet.Edge.mk α (K.injective _ _ ?_) (K.injective _ _ ?_))).symm <;>
    refine (NatTrans.naturality_apply (K.incl (MultiSimplex.zero 1)) _ α).trans ?_ <;>
    rw [hα]
  · exact ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))
  · exact ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))

variable {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}

/-- A 3-morphism between two bimodule functors in the space of strings is that of one
transformation. -/
theorem bijective_transformationCell :
    Function.Bijective fun η : F ⟶ G ↦ d.transformationCell η := by
  let A : Cat.{w, w} := P.cat 1 1 1
  refine ⟨fun η η' h ↦ ?_, fun v ↦ ?_⟩
  · have key : ∀ {x y : A} {u u' : x ⟶ y}, arrowPoint u = arrowPoint u' → u = u' := by
      intro x y u u' h
      have h' : ComposableArrows.mk₁ u = ComposableArrows.mk₁ u' :=
        congrArg (fun t : ComposableArrows (Core (ComposableArrows A 1)) 0 ↦ (t.obj 0).of) h
      exact (Functor.congr_hom h' (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    exact (d.map_bijective F G).1 (Subtype.ext (key (congrArg (fun w ↦ w.1.1.1) h)))
  · let t : ComposableArrows A 1 :=
      ((v.1.1.1 : ComposableArrows (Core (ComposableArrows A 1)) 0).obj 0).of
    have hv := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.2
    have key : ∀ {i : Fin 2} {z : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier},
        (coreNerve'.{w}.map (X := (A, op ⦋1⦌)) (Y := (A, op ⦋0⦌))
          ((P.restr (𝟙 _) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).toCatHom, (SimplexCategory.δ i).op)).app (op ⦋0⦌)
            v.1.1.1 = (objectSimplex (d.functorCell z) (MultiSimplex.zero 0)).1.1 →
          t.obj ((SimplexCategory.δ i).toOrderHom 0) = (d.functor M N).obj z := fun h ↦
      ((Functor.congr_obj restr_id _).symm.trans (congrArg (pointObj (A := A)) h)).trans
        (Functor.congr_obj (restr_id (P := P) (m := 1) (a := 1) (b := 1)) ((d.functor M N).obj _))
    have h₀ : t.obj 0 = (d.functor M N).obj F := key (i := 1) (congrArg (fun w ↦ w.1.1) hv.1)
    have h₁ : t.obj 1 = (d.functor M N).obj G := key (i := 0) (congrArg (fun w ↦ w.1.1) hv.2)
    have deg : ∀ {B : Cat.{w, w}} {z : B} {σ : ComposableArrows B 1},
        σ = ComposableArrows.mk₁ (𝟙 z) → IsEqToHom (edgeHom σ) := by
      rintro B z σ rfl
      exact ⟨rfl, rfl⟩
    let u : (d.functor M N).obj F ⟶ (d.functor M N).obj G :=
      eqToHom h₀.symm ≫ edgeHom t ≫ eqToHom h₁
    have fix : ∀ {B : Cat.{w, w}} (R : A ⥤ B), IsEqToHom (R.map (edgeHom t)) →
        HEq (R.map u) (𝟙 (R.obj ((d.functor M N).obj F))) := fun R h ↦ by
      refine IsEqToHom.heq_id ?_
      simp only [u, Functor.map_comp]
      exact ((isEqToHom_eqToHom _).map R).comp (h.comp ((isEqToHom_eqToHom _).map R))
    have hu : FixesEnds u := by
      have ha := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.1.1.2
      have hb := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.1.2
      have keyA : ∀ {i : Fin 2} {z : FiniteTensorCat.{w, w, w + 1} k},
          (coreNerve'.{w}.map (X := (A, op ⦋1⦌)) (Y := (P.cat 1 0 1, op ⦋1⦌))
            ((P.restrA 1 (SimplexCategory.δ i) 1).toCatHom, 𝟙 _)).app (op ⦋0⦌) v.1.1.1 =
            objectSimplex (d.objCell z)
              ((MultiSimplex.cons 1).obj
                (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0))) →
          HEq ((P.restrA 1 (SimplexCategory.δ i) 1).map u)
            (𝟙 ((P.restrA 1 (SimplexCategory.δ i) 1).obj ((d.functor M N).obj F))) := by
        intro i z h
        refine fix _ ?_
        have h' := congrArg (fun w : ComposableArrows (Core (ComposableArrows (P.cat 1 0 1) 1)) 0 ↦
          (w.obj 0).of) (h.trans (coreNerve_map_objPoint_degenerate _ _ _))
        exact deg (B := P.cat 1 0 1) h'
      have keyB : ∀ {i : Fin 2} {z : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier},
          (coreNerve'.{w}.map (X := (A, op ⦋1⦌)) (Y := (P.cat 1 1 0, op ⦋1⦌))
            ((P.restrB 1 1 (SimplexCategory.δ i)).toCatHom, 𝟙 _)).app (op ⦋0⦌) v.1.1.1 =
            (objectSimplex (d.bimoduleCell z)
              ((MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0))).1 →
          HEq ((P.restrB 1 1 (SimplexCategory.δ i)).map u)
            (𝟙 ((P.restrB 1 1 (SimplexCategory.δ i)).obj ((d.functor M N).obj F))) := by
        intro i z h
        refine fix _ ?_
        have h' := congrArg (fun w : ComposableArrows (Core (ComposableArrows (P.cat 1 1 0) 1)) 0 ↦
          (w.obj 0).of) (h.trans (coreNerve_map_objPoint_degenerate _ _ _))
        exact deg (B := P.cat 1 1 0) h'
      intro i
      fin_cases i
      · exact ⟨keyA ha.2, keyB (congrArg Subtype.val hb.2)⟩
      · exact ⟨keyA ha.1, keyB (congrArg Subtype.val hb.1)⟩
    obtain ⟨η, hη⟩ := (d.map_bijective F G).2 ⟨u, hu⟩
    refine ⟨η, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    refine (congrArg arrowPoint (congrArg Subtype.val hη)).trans
      (ComposableArrows.ext₀ (congrArg Core.mk ?_))
    exact ComposableArrows.ext₁ h₀.symm h₁.symm rfl

/-- The space of 3-morphisms between two bimodule functors is discrete. -/
theorem isEqToHom_hom₃_edge
    (β : ((Hom (d.functorCell F) (d.functorCell G)).obj (op (MultiSimplex.zero 0))) _⦋1⦌) :
    IsEqToHom (imageEdge ((((P.stringChart.hom (d.objCell C) (d.objCell D)).hom
      (d.bimoduleCell M) (d.bimoduleCell N)).hom (d.functorCell F) (d.functorCell G)).incl
        (MultiSimplex.zero 0)) β) := by
  have h := ((((P.stringChart.hom (d.objCell C) (d.objCell D)).hom
    (d.bimoduleCell M) (d.bimoduleCell N)).hom (d.functorCell F) (d.functorCell G)).fixed_edge
      (MultiSimplex.zero 0) β).2
  refine isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)
  have := fun i ↦ IsEqToHom.app (isEqToHom_core_iff.1 (h i)) (0 : Fin 1)
  fin_cases a
  · exact IsEqToHom.of_map_of_eq_id restr_id (this 1)
  · exact IsEqToHom.of_map_of_eq_id restr_id (this 0)

variable (F G) in
/-- Transformations are the components of the space of 3-morphisms. -/
theorem bijective_π₀_transformationCell :
    Function.Bijective fun η : F ⟶ G ↦ SSet.π₀.mk (d.transformationCell η) :=
  (bijective_π₀_mk_of_edges _ (NerveChart.injective _ _) d.isEqToHom_hom₃_edge).comp
    d.bijective_transformationCell

/-- The component of a transformation is contractible. -/
theorem isWeakEquivalence_transformationCell (η : F ⟶ G) :
    IsWeakEquivalence
      (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (d.transformationCell η)} : SSet)) :=
  isWeakEquivalence_terminal_component _ (NerveChart.injective _ _) d.isEqToHom_hom₃_edge _

end TensorMoritaCellData

end Canon
