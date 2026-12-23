/-
Presentable linear categories on the objects of a topological category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Members
import Canon.Lemmas.PrOperad.CellMap.Skeletal
import Canon.PrTensor.OperadCells

/-!
# Coherent functors of presentable linear categories on a topological category

* `LinearData`: presentable linear categories for the objects, cocontinuous linear functors for
  the morphisms, natural isomorphisms for the classes of paths, and coherent comparisons for
  composites, strict on identities.
* `LinearData.triangleIso`: the isomorphism of a triangle of morphisms and a class of paths, with
  the equation of four vertices and the values on degenerate triangles.
* `compCell`: a triangle of functors as an isomorphism of morphisms of one-member families.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

universe w

section Cells

variable {k : Type w} [CommRing k]

/-- An isomorphism between a functor and a composite of functors, as an isomorphism of morphisms
of one-member families. -/
def compCell {A B D : Pr.{w, w, w+1} k} {H : A.carrier ⥤ D.carrier} {F : A.carrier ⥤ B.carrier}
    {G : B.carrier ⥤ D.carrier} (hH : H.Additive ∧ H.Linear k ∧ PreservesColimitsOfSize.{w, w} H)
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F)
    (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G) (θ : H ≅ F ⋙ G) :
    Hom.ofFunctor H hH ⟶ Hom.ofFunctor F hF ≫ Hom.ofFunctor G hG :=
  ⟨NatIso.ofComponents (fun x => Pi.isoMk fun _ => θ.app (x 0))
    (fun {x y} a => funext fun _ => θ.hom.naturality (a 0)),
    funext fun o => by cases o <;> rfl⟩

theorem cellApp_compCell {A B D : Pr.{w, w, w+1} k} {H : A.carrier ⥤ D.carrier}
    {F : A.carrier ⥤ B.carrier} {G : B.carrier ⥤ D.carrier} (hH hF hG) (θ : H ≅ F ⋙ G)
    (x : (single A).total) (i : Fin 1) :
    cellApp (compCell hH hF hG θ) x i = θ.hom.app (x 0) :=
  rfl

theorem eqToHom_apply {A : Pr.{w, w, w+1} k} {x y : (single (k := k) A).total} (h : x = y)
    (i : Fin 1) : (eqToHom h : x ⟶ y) i = eqToHom (congrFun h i) := by
  subst h
  rfl

/-- An isomorphism of morphisms of families with the values of a transport is that transport. -/
theorem compCell_eq_eqToHom {A B D : Pr.{w, w, w+1} k} {H : A.carrier ⥤ D.carrier}
    {F : A.carrier ⥤ B.carrier} {G : B.carrier ⥤ D.carrier} (hH hF hG) (θ : H ≅ F ⋙ G)
    (e : Hom.ofFunctor H hH = Hom.ofFunctor F hF ≫ Hom.ofFunctor G hG) (e' : H = F ⋙ G)
    (hθ : θ = eqToIso e') : compCell hH hF hG θ = eqToHom e := by
  subst hθ e'
  refine cell_ext fun x => funext fun i => ?_
  rw [cellApp_eqToHom]
  rw [eqToHom_apply (k := k), cellApp_compCell, eqToIso.hom, eqToHom_app]
  rfl

end Cells

variable (k : Type w) [CommRing k] (C : Type (w + 2)) [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

set_option linter.checkUnivs false in
/-- Presentable linear categories for the objects of a topological category, functors for its
morphisms, isomorphisms for the classes of paths and coherent comparisons for composites. -/
structure LinearData
    (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) where
  /-- The category of an object. -/
  value : C → Pr.{w, w, w+1} k
  /-- The functor of a morphism. -/
  fn : ∀ {M N : C}, (M ⟶ N) → ((value M).carrier ⥤ (value N).carrier)
  good : ∀ {M N : C} (f : M ⟶ N),
    (fn f).Additive ∧ (fn f).Linear k ∧ PreservesColimitsOfSize.{w, w} (fn f)
  /-- The isomorphism of a class of paths. -/
  onPath : ∀ {M N : C} {f g : M ⟶ N}, Path.Homotopic.Quotient f g → (fn f ≅ fn g)
  onPath_trans : ∀ {M N : C} {f g h : M ⟶ N} (α : Path.Homotopic.Quotient f g)
    (β : Path.Homotopic.Quotient g h), onPath (α.trans β) = onPath α ≪≫ onPath β
  onPath_refl : ∀ {M N : C} (f : M ⟶ N), onPath (.refl f) = Iso.refl (fn f)
  fn_id : ∀ M, fn (𝟙 M) = 𝟭 _
  /-- The comparison for a composite. -/
  comp : ∀ {M N O : C} (f : M ⟶ N) (g : N ⟶ O), fn (f ≫ g) ≅ fn f ⋙ fn g
  comp_natural : ∀ {M N O : C} {f f' : M ⟶ N} {g g' : N ⟶ O}
    (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g') (x : (value M).carrier),
    (onPath (homClassComp hC α β)).hom.app x ≫ (comp f' g').hom.app x =
      (comp f g).hom.app x ≫ (fn g).map ((onPath α).hom.app x) ≫
        (onPath β).hom.app ((fn f').obj x)
  comp_assoc : ∀ {M N O O' : C} (f : M ⟶ N) (g : N ⟶ O) (h : O ⟶ O') (x : (value M).carrier),
    (comp (f ≫ g) h).hom.app x ≫ (fn h).map ((comp f g).hom.app x) =
      eqToHom (by rw [Category.assoc]) ≫ (comp f (g ≫ h)).hom.app x ≫
        (comp g h).hom.app ((fn f).obj x)
  comp_id_left : ∀ {M N : C} (g : M ⟶ N),
    comp (𝟙 M) g = eqToIso (by rw [fn_id, Category.id_comp]; rfl)
  comp_id_right : ∀ {M N : C} (f : M ⟶ N),
    comp f (𝟙 N) = eqToIso (by rw [fn_id, Category.comp_id]; rfl)

variable {k} {C} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (L : LinearData k C hC)

namespace LinearData

theorem fn_congr {M N : C} {f g : M ⟶ N} (h : f = g) : L.fn f = L.fn g :=
  h ▸ rfl

theorem onPath_cast {M N : C} {f g f' g' : M ⟶ N} (c : Path.Homotopic.Quotient f g)
    (hf : f' = f) (hg : g' = g) :
    L.onPath (c.cast hf hg) =
      eqToIso (L.fn_congr hf) ≪≫ L.onPath c ≪≫ eqToIso (L.fn_congr hg).symm := by
  subst hf hg
  simp

/-- The isomorphism of a triangle. -/
def triangleIso {M N O : C} {f : M ⟶ N} {g : N ⟶ O} {h : M ⟶ O}
    (c : Path.Homotopic.Quotient h (f ≫ g)) : L.fn h ≅ L.fn f ⋙ L.fn g :=
  L.onPath c ≪≫ L.comp f g

theorem triangleIso_app {M N O : C} {f : M ⟶ N} {g : N ⟶ O} {h : M ⟶ O}
    (c : Path.Homotopic.Quotient h (f ≫ g)) (x : (L.value M).carrier) :
    (L.triangleIso c).hom.app x = (L.onPath c).hom.app x ≫ (L.comp f g).hom.app x :=
  rfl

theorem triangleIso_unit_left {M N : C} {f : M ⟶ M} (hf : f = 𝟙 M) {g h : M ⟶ N}
    {c : Path.Homotopic.Quotient h (f ≫ g)} (e : h = f ≫ g)
    (hc : c = (Path.Homotopic.Quotient.refl (f ≫ g)).cast e rfl)
    (e' : L.fn h = L.fn f ⋙ L.fn g) : L.triangleIso c = eqToIso e' := by
  subst hf hc
  rw [triangleIso, onPath_cast, onPath_refl, comp_id_left]
  simp

theorem triangleIso_unit_right {M N : C} {f h : M ⟶ N} {g : N ⟶ N} (hg : g = 𝟙 N)
    {c : Path.Homotopic.Quotient h (f ≫ g)} (e : h = f ≫ g)
    (hc : c = (Path.Homotopic.Quotient.refl (f ≫ g)).cast e rfl)
    (e' : L.fn h = L.fn f ⋙ L.fn g) : L.triangleIso c = eqToIso e' := by
  subst hg hc
  rw [triangleIso, onPath_cast, onPath_refl, comp_id_right]
  simp

/-- The equation of four vertices. -/
theorem triangleIso_cocycle {M N O O' : C} {f : M ⟶ N} {g : N ⟶ O} {l : O ⟶ O'} {fg : M ⟶ O}
    {gl : N ⟶ O'} {e : M ⟶ O'} (c₃ : Path.Homotopic.Quotient fg (f ≫ g))
    (c₀ : Path.Homotopic.Quotient gl (g ≫ l)) (c₁ : Path.Homotopic.Quotient e (fg ≫ l))
    (c₂ : Path.Homotopic.Quotient e (f ≫ gl))
    (hc : c₁.trans (homClassComp hC c₃ (.refl l)) =
      (c₂.trans (homClassComp hC (.refl f) c₀)).cast rfl (Category.assoc f g l))
    (x : (L.value M).carrier) :
    (L.triangleIso c₁).hom.app x ≫ (L.fn l).map ((L.triangleIso c₃).hom.app x) =
      (L.triangleIso c₂).hom.app x ≫ (L.triangleIso c₀).hom.app ((L.fn f).obj x) := by
  have h₁ := L.comp_natural c₃ (.refl l) x
  have h₂ := L.comp_natural (.refl f) c₀ x
  rw [onPath_refl] at h₁ h₂
  simp only [Iso.refl_hom, NatTrans.id_app, Category.comp_id] at h₁
  simp only [Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.map_id] at h₂
  have hq := congrArg (fun q => (L.onPath q).hom.app x) hc
  simp only [onPath_trans, onPath_cast, Iso.trans_hom, eqToIso.hom, NatTrans.comp_app,
    eqToHom_app, eqToHom_refl, Category.id_comp] at hq
  simp only [triangleIso_app, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₁, comp_assoc, ← reassoc_of% h₂]
  simp only [← Category.assoc]
  rw [hq]
  simp

/-- Triangles with equal sides and classes have equal cells. -/
theorem tri_compCell_congr {M N O : C} {f f' : M ⟶ N} {g g' : N ⟶ O} {h h' : M ⟶ O}
    (hf : f = f') (hg : g = g') (hh : h = h') {c : Path.Homotopic.Quotient h (f ≫ g)}
    {c' : Path.Homotopic.Quotient h' (f' ≫ g')}
    (hc : c = c'.cast hh (congrArg₂ (· ≫ ·) hf hg)) :
    (⟨_, _, _, Hom.ofFunctor (L.fn f) (L.good f), Hom.ofFunctor (L.fn g) (L.good g),
        Hom.ofFunctor (L.fn h) (L.good h),
        compCell (L.good h) (L.good f) (L.good g) (L.triangleIso c)⟩ : Tri k) =
      ⟨_, _, _, Hom.ofFunctor (L.fn f') (L.good f'), Hom.ofFunctor (L.fn g') (L.good g'),
        Hom.ofFunctor (L.fn h') (L.good h'),
        compCell (L.good h') (L.good f') (L.good g') (L.triangleIso c')⟩ := by
  subst hf hg hh
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hc
  subst hc
  rfl

end LinearData

end FactorizationHomology.Bridge

end
