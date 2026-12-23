/-
Slices of nerves on the image of a functor, as nerves of comma categories.
-/
import Canon.Other.Proofs.HigherCategory.Morita.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.VertexSlices
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Slices of nerves as comma categories

Let `ι : K ⥤ D` be a fully faithful functor out of a small category, injective on objects, and `P`
the property of a vertex of the nerve of `D` that it comes from `K`.  The slice over an object `d`
on these vertices is the nerve of the comma category of `ι` over `d`.  A section over a functor
`χ : D ⥤ I` restricts to diagrams on small categories over `D`, and its cocone on such a slice is
the diagram of the prism of the comma category.

## Main definitions

* `Canon.RelativeExtension.nerveProj χ`, `Canon.RelativeExtension.sectionDiagram`
* `Canon.RelativeExtension.commaCylinder ι d`, `Canon.RelativeExtension.commaToSlice`

## Main results

* `Canon.RelativeExtension.isIso_commaToSlice`
* `Canon.RelativeExtension.commaToSlice_sliceCocone`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open SSet.overVertex (initialFace collapseMap extendLast)

universe u

noncomputable section

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {D : Type u} [Category.{0} D] (χ : D ⥤ I)

/-- The nerve of a functor into a small category, in the universe of its source. -/
def nerveProj : nerve D ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I) where
  app _ := ↾fun σ ↦ ⟨σ ⋙ χ⟩

variable {J J' : Type} [SmallCategory J] [SmallCategory J']

/-- A functor with a natural arrow to an object, as simplices over the object. -/
def overOfFunctor (G : J ⥤ D) {c : I} (β : G ⋙ χ ⟶ (Functor.const J).obj c) :
    SSet.uliftFunctor.{u, 0}.obj (nerve J) ⟶ (over (nerveProj χ) c : SSet.{u}) where
  app m := ↾fun x ↦ mk (nerveProj χ) (x.down ⋙ G : ComposableArrows D m.unop.len)
    (β.app (x.down.obj (Fin.last _)))
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Eq.trans ?_ (map_mk (p := nerveProj χ) g _ _).symm
    refine congrArg (mk (nerveProj χ) _) ?_
    refine Eq.trans ?_ (congrArg (fun f ↦ f ≫ β.app (x.down.obj (Fin.last _)))
      (Category.id_comp _).symm)
    exact ((β.naturality (x.down.map (homOfLE
      (Fin.le_last (g.unop.toOrderHom (Fin.last _)))))).trans (Category.comp_id _)).symm

variable {F : I ⥤ SSet.{u}}

/-- The diagram of a section on a functor with a natural arrow to an object. -/
def sectionDiagram (Φ : PartialSection (nerveProj χ) F fun {_} _ ↦ True) (G : J ⥤ D) {c : I}
    (β : G ⋙ χ ⟶ (Functor.const J).obj c) :
    SSet.uliftFunctor.{u, 0}.obj (nerve J) ⟶ F.obj c :=
  Φ.lift (nerveProj χ) (overOfFunctor χ G β) fun _ _ ↦ trivial

/-- The diagram of a partial section on a functor whose values have the property. -/
def partialDiagram {P : (nerve D : SSet.{u}) _⦋0⦌ → Prop}
    (Φ : PartialSection (nerveProj χ) F fun {m} σ ↦
      σ ∈ ((nerve D : SSet.{u}).fullSubcomplex_o P).obj m)
    (G : J ⥤ D) {c : I} (β : G ⋙ χ ⟶ (Functor.const J).obj c)
    (hG : ∀ j, P (ComposableArrows.mk₀ (G.obj j))) :
    SSet.uliftFunctor.{u, 0}.obj (nerve J) ⟶ F.obj c :=
  Φ.lift (nerveProj χ) (overOfFunctor χ G β) fun _ x i ↦ by
    refine (congrArg P ?_).mp (hG (x.down.obj i))
    exact ComposableArrows.ext₀ rfl

variable (Φ : PartialSection (nerveProj χ) F fun {_} _ ↦ True) (G : J ⥤ D) {c : I}
  (β : G ⋙ χ ⟶ (Functor.const J).obj c)

/-- The value of the diagram of a section at an object. -/
theorem sectionDiagram_app_mk₀ (j : J) :
    (sectionDiagram χ Φ G β).app (op ⦋0⦌) ⟨ComposableArrows.mk₀ j⟩ =
      vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ (G.obj j)) (β.app j) := by
  have key : ∀ (v : ComposableArrows D 0), v = ComposableArrows.mk₀ (G.obj j) →
      ∀ (φ : χ.obj (v.obj 0) ⟶ c), HEq φ (β.app j) →
      Φ.val c (mk (nerveProj χ) (m := op ⦋0⦌) v φ) trivial =
        vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ (G.obj j)) (β.app j) := by
    rintro _ rfl φ hφ
    obtain rfl := eq_of_heq hφ
    rfl
  exact key (ComposableArrows.mk₀ j ⋙ G) (ComposableArrows.ext₀ rfl) (β.app j) HEq.rfl

section Comma

variable {K : Type} [SmallCategory K] (ι : K ⥤ D) (d : D)

/-- A thin category with a terminal object added is thin. -/
instance {C : Type} [SmallCategory C] [Quiver.IsThin C] : Quiver.IsThin (WithTerminal C) :=
  fun
    | .of x, .of y => ⟨fun f g ↦ Subsingleton.elim (α := x ⟶ y) f g⟩
    | .of _, .star => ⟨fun _ _ ↦ (WithTerminal.starTerminal).hom_ext _ _⟩
    | .star, .of _ => ⟨fun f _ ↦ (WithTerminal.false_of_from_star f).elim⟩
    | .star, .star => ⟨fun _ _ ↦ (WithTerminal.starTerminal).hom_ext _ _⟩

/-- The comma category with the object added as terminal object, over `D`. -/
def commaCone : WithTerminal (CostructuredArrow ι d) ⥤ D :=
  WithTerminal.lift (CostructuredArrow.proj ι d ⋙ ι) (fun x ↦ x.hom)
    fun _ _ f ↦ CostructuredArrow.w f

/-- The arrows of the cone to its end. -/
def commaConeToEnd : commaCone ι d ⟶ (Functor.const _).obj d where
  app
    | .of x => x.hom
    | .star => 𝟙 d
  naturality := by
    rintro (x | _) (y | _) f
    · exact (CostructuredArrow.w (WithTerminal.down f)).trans (Category.comp_id _).symm
    · exact (Category.comp_id _).trans (Category.comp_id _).symm
    · exact (WithTerminal.false_of_from_star f).elim
    · exact (Category.comp_id _).trans (Category.comp_id _).symm

/-- The prism over a category, collapsed at its end to the added terminal object. -/
def prismToCone (C : Type) [SmallCategory C] : Fin 2 × C ⥤ WithTerminal C :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    ({ app := fun _ ↦ WithTerminal.starTerminal.from _
       naturality := fun _ _ _ ↦ WithTerminal.starTerminal.hom_ext _ _ } :
      WithTerminal.incl ⟶ (Functor.const C).obj WithTerminal.star))

/-- The prism of the comma category, ending at the object. -/
def commaCylinder : Fin 2 × CostructuredArrow ι d ⥤ D :=
  prismToCone _ ⋙ commaCone ι d

/-- The arrows of the prism to its end. -/
def commaCylinderToEnd : commaCylinder ι d ⟶ (Functor.const _).obj d :=
  Functor.whiskerLeft (prismToCone _) (commaConeToEnd ι d)

/-- A vertex of a chain continued by one vertex, in the positions of the chain with an end
added. -/
def topPosition (m : ℕ) : Fin (m + 1 + 1) → WithTerminal (Fin (m + 1)) :=
  Fin.lastCases WithTerminal.star fun i ↦ WithTerminal.of i

/-- The end of the continued chain. -/
theorem topPosition_last (m : ℕ) : topPosition m (Fin.last _) = WithTerminal.star :=
  Fin.lastCases_last (motive := fun _ ↦ WithTerminal (Fin (m + 1)))

/-- The other positions of the continued chain. -/
theorem topPosition_castSucc (m : ℕ) (i : Fin (m + 1)) :
    topPosition m i.castSucc = WithTerminal.of i :=
  Fin.lastCases_castSucc (motive := fun _ ↦ WithTerminal (Fin (m + 1))) i

/-- The positions grow along the chain. -/
theorem nonempty_topPosition_hom (m : ℕ) {i j : Fin (m + 1 + 1)} (hij : i ≤ j) :
    Nonempty (topPosition m i ⟶ topPosition m j) := by
  induction j using Fin.lastCases with
  | last =>
    rw [topPosition_last]
    exact ⟨WithTerminal.starTerminal.from _⟩
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
    | cast i =>
      rw [topPosition_castSucc, topPosition_castSucc]
      exact ⟨WithTerminal.incl.map (homOfLE (Fin.castSucc_le_castSucc_iff.1 hij))⟩

/-- The positions of a chain continued by one vertex, as a functor. -/
def topPositions (m : ℕ) : Fin (m + 1 + 1) ⥤ WithTerminal (Fin (m + 1)) where
  obj := topPosition m
  map f := (nonempty_topPosition_hom m (leOfHom f)).some
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- A chain of the comma category, continued by the object. -/
def commaChain {m : ℕ} (x : ComposableArrows (CostructuredArrow ι d) m) :
    ComposableArrows D (m + 1) :=
  topPositions m ⋙ WithTerminal.map x ⋙ commaCone ι d

/-- Functors into a thin category with the same objects are equal. -/
theorem functor_ext_of_obj_thin {A B : Type} [Category A] [Category B] [Quiver.IsThin B] {f g : A ⥤ B}
    (h : ∀ a, f.obj a = g.obj a) : f = g :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

/-- Adjoining terminal objects respects composites. -/
theorem map_comp_withTerminal {A B C : Type} [Category A] [Category B] [Category C]
    (f : A ⥤ B) (g : B ⥤ C) :
    WithTerminal.map f ⋙ WithTerminal.map g = WithTerminal.map (f ⋙ g) := by
  refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) ?_
  rintro (x | _) (y | _) h
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact WithTerminal.starTerminal.hom_ext _ _
  · exact (WithTerminal.false_of_from_star h).elim
  · exact WithTerminal.starTerminal.hom_ext _ _

/-- An arrow of a continued chain is given by any arrow between its positions. -/
theorem commaChain_map_heq {m : ℕ} (x : ComposableArrows (CostructuredArrow ι d) m)
    {i j : Fin (m + 1 + 1)} (f : i ⟶ j) {a b : WithTerminal (Fin (m + 1))}
    (ha : topPosition m i = a) (hb : topPosition m j = b) (u : a ⟶ b) :
    HEq ((commaChain ι d x).map f) ((WithTerminal.map x ⋙ commaCone ι d).map u) := by
  subst ha hb
  exact heq_of_eq (congrArg (WithTerminal.map x ⋙ commaCone ι d).map (Subsingleton.elim _ _))

/-- Continued chains are natural. -/
theorem commaChain_whiskerLeft {a b : SimplexCategory} (g : a ⟶ b)
    (x : ComposableArrows (CostructuredArrow ι d) b.len) :
    commaChain ι d (x.whiskerLeft g.toOrderHom.monotone.functor) =
      (commaChain ι d x).whiskerLeft (extendLast g).toOrderHom.monotone.functor := by
  have e : topPositions a.len ⋙ WithTerminal.map g.toOrderHom.monotone.functor =
      (extendLast g).toOrderHom.monotone.functor ⋙ topPositions b.len :=
    functor_ext_of_obj_thin fun i ↦ by
      show (WithTerminal.map g.toOrderHom.monotone.functor).obj (topPosition a.len i) =
        topPosition b.len ((extendLast g).toOrderHom i)
      induction i using Fin.lastCases with
      | last => rw [topPosition_last, SSet.overVertex.extendLast_last, topPosition_last]; rfl
      | cast i =>
        rw [topPosition_castSucc, SSet.overVertex.extendLast_castSucc, topPosition_castSucc]; rfl
  calc commaChain ι d (x.whiskerLeft g.toOrderHom.monotone.functor)
      = topPositions a.len ⋙ WithTerminal.map (g.toOrderHom.monotone.functor ⋙ x) ⋙
          commaCone ι d := rfl
    _ = (topPositions a.len ⋙ WithTerminal.map g.toOrderHom.monotone.functor) ⋙
          WithTerminal.map x ⋙ commaCone ι d := by rw [← map_comp_withTerminal]; rfl
    _ = _ := by rw [e]; rfl

variable (P : (nerve D : SSet.{u}) _⦋0⦌ → Prop)
  (hP : ∀ k : K, P (ComposableArrows.mk₀ (ι.obj k)))

/-- Chains of the comma category in the slice over the object on the vertices with the
property. -/
def commaToSlice :
    SSet.uliftFunctor.{u, 0}.obj (nerve (CostructuredArrow ι d)) ⟶
      (slice P (ComposableArrows.mk₀ d : (nerve D : SSet.{u}) _⦋0⦌) : SSet.{u}) where
  app m := ↾fun x ↦ ⟨⟨commaChain ι d x.down, ComposableArrows.ext₀ (by
      show (WithTerminal.map x.down ⋙ commaCone ι d).obj (topPosition _ (Fin.last _)) = d
      rw [topPosition_last]; rfl)⟩, fun i ↦ by
    refine (congrArg P ?_).mp (hP ((x.down.obj i).left))
    refine ComposableArrows.ext₀ (Eq.symm ?_)
    show (WithTerminal.map x.down ⋙ commaCone ι d).obj (topPosition _ i.castSucc) = _
    rw [topPosition_castSucc]; rfl⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (Subtype.ext (commaChain_whiskerLeft ι d g.unop x.down))

/-- A collapsed prism position of a chain. -/
theorem collapse_topPositions {a : SimplexCategory} (t : a ⟶ ⦋1⦌) :
    (collapseMap a t).toOrderHom.monotone.functor ⋙ topPositions a.len =
      Functor.prod' t.toOrderHom.monotone.functor (𝟭 _) ⋙ prismToCone (Fin (a.len + 1)) :=
  functor_ext_of_obj_thin fun i ↦ by
    show topPosition a.len (if t.toOrderHom i = 0 then i.castSucc else Fin.last _) =
      (prismToCone (Fin (a.len + 1))).obj (t.toOrderHom i, i)
    split_ifs with h
    · rw [topPosition_castSucc, h]; rfl
    · rw [topPosition_last]
      generalize t.toOrderHom i = z at h
      match z with
      | 0 => exact absurd rfl h
      | 1 => rfl

/-- Collapsing prisms respects functors. -/
theorem prismToCone_map {A B : Type} [SmallCategory A] [SmallCategory B] (f : A ⥤ B) :
    prismToCone A ⋙ WithTerminal.map f = (𝟭 (Fin 2)).prod f ⋙ prismToCone B := by
  refine CategoryTheory.Functor.hext (fun ⟨i, a⟩ ↦ match i with
    | 0 => rfl
    | 1 => rfl) ?_
  rintro ⟨i, a⟩ ⟨i', a'⟩ ⟨h, g⟩
  match i, i' with
  | 0, 0 =>
    refine heq_of_eq ?_
    show f.map (𝟙 a ≫ g) = 𝟙 (f.obj a) ≫ f.map g
    simp
  | 0, 1 => exact heq_of_eq (WithTerminal.starTerminal.hom_ext _ _)
  | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
  | 1, 1 => exact heq_of_eq (WithTerminal.starTerminal.hom_ext _ _)

/-- The collapsed positions of a chain in a category with an end added. -/
theorem collapse_topPositions_map {C : Type} [SmallCategory C] {a : SimplexCategory}
    (t : a ⟶ ⦋1⦌) (x : ComposableArrows C a.len) :
    (collapseMap a t).toOrderHom.monotone.functor ⋙ topPositions a.len ⋙ WithTerminal.map x =
      Functor.prod' t.toOrderHom.monotone.functor x ⋙ prismToCone C := by
  rw [← Functor.assoc, collapse_topPositions, Functor.assoc, prismToCone_map]
  rfl

/-- The arrows of the prism to an object under the image of its end. -/
def commaLeg {c : I} (h : χ.obj d ⟶ c) :
    commaCylinder ι d ⋙ χ ⟶ (Functor.const _).obj c where
  app y := χ.map ((commaCylinderToEnd ι d).app y) ≫ h
  naturality y y' f := by
    refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.comp_id _).symm
    refine congrArg (· ≫ h) ((χ.map_comp _ _).symm.trans (congrArg χ.map ?_))
    exact ((commaCylinderToEnd ι d).naturality f).trans (Category.comp_id _)

/-- An arrow of the cone into its end is the arrow to it. -/
theorem commaCone_map_to_star {a b : WithTerminal (CostructuredArrow ι d)} (f : a ⟶ b)
    (hb : b = WithTerminal.star) :
    (commaCone ι d).map f ≫ eqToHom (congrArg (commaCone ι d).obj hb) =
      (commaConeToEnd ι d).app a := by
  subst hb
  refine (Category.comp_id _).trans ?_
  cases a <;> rfl

/-- The cocone of a section on the slice, on chains of the comma category, is the diagram of the
prism of the comma category. -/
theorem commaToSlice_sliceCocone {c : I} (h : χ.obj d ⟶ c) :
    commaToSlice ι d P hP ▷ Δ[1] ≫
        sliceCocone (nerveProj χ) (P := P) Φ (ComposableArrows.mk₀ d) h =
      Canon.nerveCylinder.{u} _ ≫ sectionDiagram χ Φ (commaCylinder ι d) (commaLeg χ ι d h) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ ↦ Φ.val_congr ?_ _ trivial
  let t' := SSet.stdSimplex.objEquiv t
  let g := (collapseMap m.unop t').op
  let σ : (slice P (ComposableArrows.mk₀ d : (nerve D : SSet.{u}) _⦋0⦌) : SSet.{u}).obj m :=
    (commaToSlice ι d P hP).app m ⟨x⟩
  refine (map_mk (p := nerveProj χ) g _ _).trans ?_
  let y : ComposableArrows (Fin 2 × CostructuredArrow ι d) m.unop.len :=
    Functor.prod' (SimplexCategory.toCat.map t').toFunctor x
  -- the collapsed chain in the cone
  have e : (collapseMap m.unop t').toOrderHom.monotone.functor ⋙ topPositions m.unop.len ⋙
      WithTerminal.map x = y ⋙ prismToCone _ := collapse_topPositions_map t' x
  have key : ∀ (σ₁ σ₂ : ComposableArrows D m.unop.len), σ₁ = σ₂ →
      ∀ (φ₁ : χ.obj (σ₁.obj (Fin.last _)) ⟶ c) (φ₂ : χ.obj (σ₂.obj (Fin.last _)) ⟶ c),
      HEq φ₁ φ₂ → mk (nerveProj χ) (m := m) σ₁ φ₁ = mk (nerveProj χ) (m := m) σ₂ φ₂ := by
    rintro σ₁ _ rfl φ₁ φ₂ hφ
    rw [eq_of_heq hφ]
  refine key _ (y ⋙ commaCylinder ι d) (congrArg (· ⋙ commaCone ι d) e) _ _ ?_
  -- the arrow to the end
  let q := WithTerminal.map x
  let i := (collapseMap m.unop t').toOrderHom (Fin.last m.unop.len)
  let f := (topPositions m.unop.len ⋙ q).map (homOfLE (Fin.le_last i))
  have hlast : (topPositions m.unop.len ⋙ q).obj (Fin.last _) = WithTerminal.star := by
    show q.obj (topPosition _ (Fin.last _)) = _
    rw [topPosition_last]; rfl
  have hf := commaCone_map_to_star ι d f hlast
  have hobj : (topPositions m.unop.len ⋙ q).obj i = (prismToCone _).obj (y.obj (Fin.last _)) :=
    Functor.congr_obj e (Fin.last _)
  have hv : HEq ((commaConeToEnd ι d).app ((topPositions m.unop.len ⋙ q).obj i))
      ((commaConeToEnd ι d).app ((prismToCone _).obj (y.obj (Fin.last _)))) := by
    rw [hobj]
  rw [← hf] at hv
  have hr : restrictHom (nerveProj χ) g σ.1.1 ≫ eqToHom (last_obj (nerveProj χ) σ) ≫ h =
      χ.map ((commaCone ι d).map f ≫ eqToHom (congrArg (commaCone ι d).obj hlast)) ≫ h := by
    rw [Functor.map_comp, eqToHom_map]
    simp only [restrictHom]
    exact (congrArg (· ≫ eqToHom _ ≫ h) (Category.id_comp _)).trans (Category.assoc _ _ _).symm
  refine (heq_of_eq hr).trans ?_
  have hw : ∀ (a a' : D) (u₁ : a ⟶ d) (u₂ : a' ⟶ d), a = a' → HEq u₁ u₂ →
      HEq (χ.map u₁ ≫ h) (χ.map u₂ ≫ h) := by
    rintro a _ u₁ u₂ rfl hu
    rw [eq_of_heq hu]
  exact hw _ _ _ _ (congrArg (commaCone ι d).obj hobj) hv

end Comma

end Canon.RelativeExtension

end
