import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SmashProductStructure.Sanity
import Canon.Lemmas.InfinityCat.ZeroSpectrum
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.FunctorComplexHo
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.NerveZeroVertex
import Canon.Lemmas.SSet.SupportedDiagram
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Tests: pointed objects, prespectrum objects

Tests for `SSet.pointedObjectCategory` (the edges of `C` out of a final object, as a full
simplicial subset of `Fun(Δ¹, C)`) and for `SSet.prespectrumObjects` (the diagrams
`N(ℤ × ℤ) ⟶ C` with zero objects off the diagonal, as a full simplicial subset of
`Fun(N(ℤ × ℤ), C)`).

* In the nerve of a category `D`, an arrow `x ⟶ y` is a vertex of `C_*` exactly when `x` is a
  terminal object; in the nerve of the category of sets a set with a point is one, and two
  points of one set give different vertices with the same underlying object.
* For a small category `D` the pointed objects of its nerve are the nerve of the category of
  arrows out of terminal objects, which is equivalent to the undercategory of any one terminal
  object; so they have a zero object, which lies over the terminal object.
* A functor `N(ℤ × ℤ) ⟶ C` is a vertex of `PSp(C)` exactly when its values off the diagonal are
  zero objects, and a simplex lies in `PSp(C)` as soon as its vertices do. In the nerve of a
  category the functors `ℤ × ℤ ⥤ D` with zero objects off the diagonal are prespectrum objects;
  for abelian groups the diagram with `ℤ` in every diagonal spot is one, with non-zero diagonal
  values, and a diagram with `ℤ` at a point off the diagonal is not. The nerve of `0 < 1` has no
  prespectrum objects, and spectrum objects of the nerve of a pointed category are prespectrum
  objects.
-/

namespace SSet.SpectrumSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

universe v u

/-! ### Pointed objects -/

section Pointed

variable {C : SSet.{u}}

/-- A diagram `Δ¹ ⟶ C` is a vertex of `C_*` exactly when its value at the vertex `0` of `Δ¹` is
a final object of `C`. -/
theorem mem_pointedObjectCategory_iff (F : ((ihom Δ[1]).obj C) _⦋0⦌) :
    F ∈ (pointedObjectCategory C).obj (op ⦋0⦌) ↔
      IsHomTerminal C ((homOfVertex F).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [pointedObjectCategory, vertex_mem_fullSubcomplex_iff_pred]

/-- An edge of `C` is a vertex of `C_*` exactly when its source is a final object of `C`. -/
theorem edge_mem_pointedObjectCategory_iff (e : C _⦋1⦌) :
    diagramVertex (yonedaEquiv.symm e) ∈ (pointedObjectCategory C).obj (op ⦋0⦌) ↔
      IsHomTerminal C (C.δ 1 e) := by
  rw [mem_pointedObjectCategory_iff, homOfVertex_diagramVertex_eq,
    yonedaEquiv_symm_app_vertex_zero]

/-- The forgetful functor sends an edge `* ⟶ x` to its target `x`. -/
theorem forget_app_edge (e : C _⦋1⦌)
    (h : diagramVertex (yonedaEquiv.symm e) ∈ (pointedObjectCategory C).obj (op ⦋0⦌)) :
    (pointedObjectCategory.forget C).app (op ⦋0⦌) ⟨diagramVertex (yonedaEquiv.symm e), h⟩ =
      C.δ 0 e := by
  change (evalAt C (stdSimplex.obj₀Equiv.symm 1)).app _ (diagramVertex (yonedaEquiv.symm e)) = _
  rw [evalAt_app_diagramVertex, yonedaEquiv_symm_app_vertex_one]

/-- `C_*` is full in `Fun(Δ¹, C)`: a simplex lies in it as soon as its vertices do. -/
theorem simplex_mem_pointedObjectCategory_iff {n : SimplexCategoryᵒᵖ}
    (σ : ((ihom Δ[1]).obj C).obj n) :
    σ ∈ (pointedObjectCategory C).obj n ↔ ∀ f : ⦋0⦌ ⟶ n.unop,
      ((ihom Δ[1]).obj C).map f.op σ ∈ (pointedObjectCategory C).obj (op ⦋0⦌) := by
  simp only [pointedObjectCategory, vertex_mem_fullSubcomplex_iff_pred]
  exact Iff.rfl

variable {D : Type u} [Category.{v} D]

/-- In the nerve of a category `D`, an arrow `f : x ⟶ y` is a vertex of `N(D)_*` exactly when
`x` is a terminal object of `D`. -/
theorem arrow_mem_pointedObjectCategory_nerve_iff {x y : D} (f : x ⟶ y) :
    diagramVertex (yonedaEquiv.symm (nerve.edgeMk f).edge) ∈
      (pointedObjectCategory (nerve D)).obj (op ⦋0⦌) ↔ Nonempty (IsTerminal x) :=
  (edge_mem_pointedObjectCategory_iff _).trans
    ((iff_of_eq (congrArg (IsHomTerminal (nerve D)) (nerve.edgeMk f).src_eq)).trans
      (isHomTerminal_nerve_iff_isTerminal x))

/-- In the nerve of a category, the forgetful functor sends an arrow `f : x ⟶ y` out of a
terminal object to `y`. -/
theorem forget_app_arrow_nerve {x y : D} (f : x ⟶ y)
    (F : (pointedObjectCategory (nerve D) : SSet).obj (op ⦋0⦌))
    (hF : F.1 = diagramVertex (yonedaEquiv.symm (nerve.edgeMk f).edge)) :
    (pointedObjectCategory.forget (nerve D)).app _ F = nerveEquiv.symm y := by
  obtain ⟨F, h⟩ := F
  subst hF
  exact (forget_app_edge _ h).trans (nerve.edgeMk f).tgt_eq

/-- Different arrows of a category name different edges of its nerve. -/
theorem edgeMk_edge_injective {x y : D} {f g : x ⟶ y}
    (h : (nerve.edgeMk f).edge = (nerve.edgeMk g).edge) : f = g := by
  have key : ∀ F G : ComposableArrows D 1, F = G → HEq F.hom G.hom := by
    rintro F _ rfl
    rfl
  exact eq_of_heq (key _ _ h)

/-- Pointed sets: a set `X` with a point `a`, as the arrow `* ⟶ X` at `a`, is a vertex of
`N(Set)_*`. -/
theorem point_mem_pointedObjectCategory {X : Type} (a : X) :
    diagramVertex (yonedaEquiv.symm
      (nerve.edgeMk (TypeCat.ofHom fun _ : PUnit.{1} ↦ a)).edge) ∈
      (pointedObjectCategory (nerve Type)).obj (op ⦋0⦌) :=
  (arrow_mem_pointedObjectCategory_nerve_iff _).2 ⟨Types.isTerminalPUnit⟩

/-- The identity of the two-element set is not a vertex of `N(Set)_*`: its source is not a
one-element set. -/
theorem id_bool_not_mem_pointedObjectCategory :
    diagramVertex (yonedaEquiv.symm (nerve.edgeMk (𝟙 Bool)).edge) ∉
      (pointedObjectCategory (nerve Type)).obj (op ⦋0⦌) := by
  rw [arrow_mem_pointedObjectCategory_nerve_iff]
  rintro ⟨h⟩
  have h' := congrArg (fun f : PUnit.{1} ⟶ Bool ↦ f PUnit.unit)
    (h.hom_ext (TypeCat.ofHom fun _ ↦ true) (TypeCat.ofHom fun _ ↦ false))
  exact Bool.noConfusion h'

/-- The two points of the two-element set give different vertices of `N(Set)_*` with the same
underlying set: the forgetful functor is not injective on vertices. -/
theorem point_true_ne_point_false :
    diagramVertex (yonedaEquiv.symm
      (nerve.edgeMk (TypeCat.ofHom fun _ : PUnit.{1} ↦ true)).edge) ≠
      diagramVertex (yonedaEquiv.symm
        (nerve.edgeMk (TypeCat.ofHom fun _ : PUnit.{1} ↦ false)).edge) := by
  intro h
  have h' := congrArg (fun f : PUnit.{1} ⟶ Bool ↦ f PUnit.unit)
    (edgeMk_edge_injective (yonedaEquiv.symm.injective (diagramVertex_injective h)))
  exact Bool.noConfusion h'

/-- In the nerve of the order `0 < 1`, the arrow `0 ⟶ 1` is not a vertex of the pointed
objects: its source `0` is initial, not terminal, and its target is terminal. -/
theorem zero_le_one_not_mem_pointedObjectCategory :
    diagramVertex (yonedaEquiv.symm
      (nerve.edgeMk (homOfLE (zero_le_one : (0 : Fin 2) ≤ 1))).edge) ∉
      (pointedObjectCategory (nerve (Fin 2))).obj (op ⦋0⦌) := by
  rw [arrow_mem_pointedObjectCategory_nerve_iff]
  rintro ⟨h⟩
  exact absurd (leOfHom (h.from (1 : Fin 2))) (by decide)

/-- In the nerve of the order `0 < 1`, the identity of the greatest element `1` is a vertex of
the pointed objects. -/
theorem id_one_mem_pointedObjectCategory :
    diagramVertex (yonedaEquiv.symm (nerve.edgeMk (𝟙 (1 : Fin 2))).edge) ∈
      (pointedObjectCategory (nerve (Fin 2))).obj (op ⦋0⦌) :=
  (arrow_mem_pointedObjectCategory_nerve_iff _).2
    ⟨IsTerminal.ofUniqueHom (fun y ↦ homOfLE (Fin.le_last y)) fun _ _ ↦ Subsingleton.elim _ _⟩

end Pointed

/-! ### Pointed objects of the nerve of a category: the undercategory, the zero object -/

section PointedNerve

variable {D : Type u} [SmallCategory D]

/-- The value of an arrow at a point of the edge `Δ[1]`, on nerves. -/
def arrowEval : (Δ[1] : SSet.{u}) ⊗ nerve (ComposableArrows D 1) ⟶ nerve D where
  app _ := ↾fun x ↦ (x.2.prod' (stdSimplex.objEquiv x.1).toOrderHom.monotone.functor) ⋙
    Functor.uncurry.obj (𝟭 (ComposableArrows D 1))
  naturality _ _ _ := rfl

/-- The diagrams `Δ¹ ⟶ N(D)` named by a string of arrows of `D`. -/
def arrowsToFun : nerve (ComposableArrows D 1) ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D) :=
  curry arrowEval

/-- The prism as a product of the categories `[n]` and `[1]`. -/
def prismDown (n : ℕ) : ULift.{u} (Fin 2 × Fin (n + 1)) ⥤ Fin (n + 1) × Fin 2 where
  obj p := (p.down.2, p.down.1)
  map f := (homOfLE (leOfHom f).2, homOfLE (leOfHom f).1)

/-- The product of the categories `[n]` and `[1]` as the prism. -/
def prismUp (n : ℕ) : Fin (n + 1) × Fin 2 ⥤ ULift.{u} (Fin 2 × Fin (n + 1)) where
  obj p := ⟨(p.2, p.1)⟩
  map f := homOfLE ⟨leOfHom f.2, leOfHom f.1⟩

/-- A string of arrows as a functor on the prism. -/
def toPrismFunctor {n : ℕ} (τ : ComposableArrows (ComposableArrows D 1) n) :
    ULift.{u} (Fin 2 × Fin (n + 1)) ⥤ D :=
  prismDown n ⋙ Functor.uncurry.obj τ

/-- Functors on the prism and strings of arrows correspond. -/
theorem toPrismFunctor_bijective (n : ℕ) :
    Function.Bijective (toPrismFunctor (D := D) (n := n)) := by
  have hud : prismUp.{u} n ⋙ prismDown n = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hdu : prismDown.{u} n ⋙ prismUp n = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  refine Function.bijective_iff_has_inverse.2
    ⟨fun G ↦ Functor.curry.obj (prismUp n ⋙ G), fun τ ↦ ?_, fun G ↦ ?_⟩
  · change Functor.curry.obj ((prismUp n ⋙ prismDown n) ⋙ Functor.uncurry.obj τ) = τ
    rw [hud, Functor.id_comp, Functor.curry_obj_uncurry_obj]
  · change prismDown n ⋙ Functor.uncurry.obj (Functor.curry.obj (prismUp n ⋙ G)) = G
    rw [Functor.uncurry_obj_curry_obj, ← Functor.assoc, hdu, Functor.id_comp]

theorem uncurry_arrowsToFun {n : ℕ} (τ : (nerve (ComposableArrows D 1)) _⦋n⦌) :
    uncurry (yonedaEquiv.symm (arrowsToFun.app _ τ)) =
      (prodStdSimplex.isoNerve 1 n).hom ≫ nerveMap (toPrismFunctor τ) := by
  rw [show yonedaEquiv.symm (arrowsToFun.app _ τ) = yonedaEquiv.symm τ ≫ arrowsToFun (D := D) from
      (yonedaEquiv_symm_comp _ _).symm, arrowsToFun, uncurry_natural_left, uncurry_curry]
  rfl

theorem isIso_arrowsToFun : IsIso (arrowsToFun (D := D)) := by
  have : ∀ d, IsIso ((arrowsToFun (D := D)).app d) := by
    rintro ⟨⟨n⟩⟩
    rw [isIso_iff_bijective]
    have e : (fun τ ↦ uncurry (yonedaEquiv.symm (arrowsToFun.app (op ⦋n⦌) τ))) =
        fun τ ↦ (prodStdSimplex.isoNerve.{u} 1 n).hom ≫
          nerveMap (toPrismFunctor (D := D) τ) := funext uncurry_arrowsToFun
    have hT := (nerveFunctor.fullyfaithful.homEquiv
        (X := Cat.of (ULift.{u} (Fin 2 × Fin (n + 1)))) (Y := Cat.of D)).bijective.comp
      ((Cat.Hom.equivFunctor _ _).symm.bijective.comp (toPrismFunctor_bijective (D := D) n))
    have hE : Function.Bijective fun τ ↦ (prodStdSimplex.isoNerve.{u} 1 n).hom ≫
        nerveMap (toPrismFunctor (D := D) τ) :=
      (prodStdSimplex.isoNerve.{u} 1 n).homFromEquiv.symm.bijective.comp hT
    have hU : Function.Bijective fun v : ((ihom (Δ[1] : SSet.{u})).obj (nerve D)) _⦋n⦌ ↦
        uncurry (yonedaEquiv.symm v) :=
      ((ihom.adjunction (Δ[1] : SSet.{u})).homEquiv _ _).symm.bijective.comp
        yonedaEquiv.symm.bijective
    exact (Function.Bijective.of_comp_iff' hU _).1 (by rw [Function.comp_def, e]; exact hE)
  exact NatIso.isIso_of_isIso_app _

/-- `Fun(Δ¹, N(D))` is the nerve of the category of arrows of `D`. -/
theorem nonempty_arrowNerveIso :
    Nonempty ((ihom (Δ[1] : SSet.{u})).obj (nerve D) ≅ nerve (ComposableArrows D 1)) :=
  ⟨(@asIso _ _ _ _ arrowsToFun isIso_arrowsToFun).symm⟩

/-- The arrows of `D` out of a terminal object. -/
def IsPointedArrow : ObjectProperty (ComposableArrows D 1) :=
  fun F ↦ Nonempty (IsTerminal F.left)

/-- A string of arrows names a simplex of `N(D)_*` exactly when all of them start at terminal
objects. -/
theorem arrowsToFun_mem_iff {n : ℕ} (τ : (nerve (ComposableArrows D 1)) _⦋n⦌) :
    arrowsToFun.app _ τ ∈ (pointedObjectCategory (nerve D)).obj (op ⦋n⦌) ↔
      ∀ i, IsPointedArrow (τ.obj i) := by
  have hv : ∀ v : (nerve (ComposableArrows D 1)) _⦋0⦌,
      (homOfVertex (arrowsToFun.app _ v)).app _ (stdSimplex.obj₀Equiv.symm 0) =
        nerveEquiv.symm (nerveEquiv v).left := fun v ↦ by
    rw [homOfVertex, show yonedaEquiv.symm (arrowsToFun.app _ v) =
      yonedaEquiv.symm v ≫ arrowsToFun (D := D) from (yonedaEquiv_symm_comp _ _).symm,
      arrowsToFun, uncurry_natural_left, uncurry_curry]
    exact nerveEquiv.injective rfl
  have key : ∀ f : ⦋0⦌ ⟶ ⦋n⦌, ((ihom (Δ[1] : SSet.{u})).obj (nerve D)).map f.op
      (arrowsToFun.app _ τ) = arrowsToFun.app _ ((nerve _).map f.op τ) :=
    fun f ↦ (NatTrans.naturality_apply arrowsToFun f.op τ).symm
  change (∀ f : ⦋0⦌ ⟶ ⦋n⦌, IsHomTerminal (nerve D) _) ↔ _
  simp only [key, hv, isHomTerminal_nerve_iff_isTerminal]
  exact ⟨fun h i ↦ h (SimplexCategory.const _ _ i), fun h f ↦ h (f.toOrderHom 0)⟩

/-- The inclusion of the arrows out of terminal objects, into the pointed objects. -/
def pointedComparison :
    nerve (IsPointedArrow (D := D)).FullSubcategory ⟶ pointedObjectCategory (nerve D) :=
  Subfunctor.lift (nerveMap (IsPointedArrow (D := D)).ι ≫ arrowsToFun) (by
    rintro d _ ⟨σ, -, rfl⟩
    obtain ⟨⟨n⟩⟩ := d
    exact (arrowsToFun_mem_iff _).2 fun i ↦ (σ.obj i).property)

/-- `N(D)_*` is the nerve of the category of arrows of `D` out of terminal objects. -/
theorem isIso_pointedComparison : IsIso (pointedComparison (D := D)) := by
  have := isIso_arrowsToFun (D := D)
  have : ∀ d, IsIso ((pointedComparison (D := D)).app d) := by
    rintro ⟨⟨n⟩⟩
    rw [isIso_iff_bijective]
    have hb := (isIso_iff_bijective ((arrowsToFun (D := D)).app (op ⦋n⦌))).1 inferInstance
    refine ⟨fun σ σ' h ↦ ?_, fun x ↦ ?_⟩
    · have h' : σ ⋙ IsPointedArrow.ι = σ' ⋙ IsPointedArrow.ι := hb.1 (congrArg Subtype.val h)
      refine CategoryTheory.Functor.ext
        (fun i ↦ ObjectProperty.FullSubcategory.ext (CategoryTheory.Functor.congr_obj h' i))
        fun i j f ↦ ?_
      apply (IsPointedArrow (D := D)).ι.map_injective
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact CategoryTheory.Functor.congr_hom h' f
    · obtain ⟨τ, hτ⟩ := hb.2 x.1
      have hm : ∀ i, IsPointedArrow (τ.obj i) := (arrowsToFun_mem_iff τ).1 (hτ ▸ x.2)
      exact ⟨(IsPointedArrow (D := D)).lift τ hm, Subtype.ext hτ⟩
  exact NatIso.isIso_of_isIso_app _

/-- For a terminal object `T` of `D`, the arrows out of `T` and the arrows out of terminal
objects. -/
def underToPointed {T : D} (hT : IsTerminal T) :
    Under T ⥤ (IsPointedArrow (D := D)).FullSubcategory where
  obj f := ⟨ComposableArrows.mk₁ f.hom, ⟨hT⟩⟩
  map {f g} k := ObjectProperty.homMk (ComposableArrows.homMk₁ (𝟙 T) k.right
    ((Under.w k).trans (Category.id_comp _).symm))
  map_id f := by ext1; exact ComposableArrows.hom_ext₁ rfl rfl
  map_comp k l := by ext1; exact ComposableArrows.hom_ext₁ (Category.id_comp _).symm rfl

/-- The undercategory of a terminal object is equivalent to the category of arrows out of
terminal objects: the choice of the terminal object is harmless. -/
theorem underToPointed_isEquivalence {T : D} (hT : IsTerminal T) :
    (underToPointed hT).IsEquivalence where
  faithful := ⟨fun {f g} k l h ↦ Under.UnderMorphism.ext
    (congrArg (fun m ↦ ComposableArrows.app' m 1) (congrArg InducedCategory.Hom.hom h))⟩
  full := ⟨fun {f g} m ↦ ⟨Under.homMk (m.hom.app 1) (by
      have h := m.hom.naturality (homOfLE (Fin.zero_le 1 : (0 : Fin 2) ≤ 1))
      have h0 : m.hom.app 0 = 𝟙 T := hT.hom_ext _ _
      rw [h0] at h
      exact h.trans (Category.id_comp _)),
    by ext1; exact ComposableArrows.hom_ext₁ (hT.hom_ext _ _) rfl⟩⟩
  essSurj := ⟨fun F ↦ by
    obtain ⟨hF⟩ := F.property
    exact ⟨Under.mk ((hF.from T ≫ F.obj.hom : T ⟶ F.obj.right)), ⟨ObjectProperty.isoMk _
      (ComposableArrows.isoMk₁ (hT.uniqueUpToIso hF) (Iso.refl _)
        (Category.comp_id _))⟩⟩⟩

/-- `N(D)_*` is the nerve of a category equivalent to the undercategory of any terminal object. -/
theorem exists_pointedObjectCategory_iso_nerve {T : D} (hT : IsTerminal T) :
    Nonempty ((pointedObjectCategory (nerve D) : SSet.{u}) ≅
        nerve (IsPointedArrow (D := D)).FullSubcategory) ∧
      Nonempty (Under T ≌ (IsPointedArrow (D := D)).FullSubcategory) := by
  have := isIso_pointedComparison (D := D)
  have := underToPointed_isEquivalence hT
  exact ⟨⟨(asIso pointedComparison).symm⟩, ⟨(underToPointed hT).asEquivalence⟩⟩

/-- The category of arrows out of terminal objects has a zero object, the identity of a terminal
object. -/
theorem isZero_point {T : D} (hT : IsTerminal T) :
    IsZero ((underToPointed hT).obj (Under.mk (𝟙 T))) := by
  refine ⟨fun Y ↦ ⟨⟨⟨?_⟩, fun m ↦ ?_⟩⟩, fun Y ↦ ⟨⟨⟨?_⟩, fun m ↦ ?_⟩⟩⟩
  · exact ObjectProperty.homMk (ComposableArrows.homMk₁ (Y.property.some.from T)
      (Y.property.some.from T ≫ Y.obj.hom) (Category.id_comp _))
  · ext1
    refine ComposableArrows.hom_ext₁ (Y.property.some.hom_ext _ _) ?_
    have h : (𝟙 T) ≫ m.hom.app 1 = m.hom.app 0 ≫ Y.obj.hom :=
      m.hom.naturality (homOfLE (Fin.zero_le 1 : (0 : Fin 2) ≤ 1))
    exact (Category.id_comp _).symm.trans (h.trans (congrArg (· ≫ Y.obj.hom)
      (Y.property.some.hom_ext _ _)))
  · exact ObjectProperty.homMk (ComposableArrows.homMk₁ (hT.from _) (hT.from _)
      (hT.hom_ext _ _))
  · ext1
    exact ComposableArrows.hom_ext₁ (hT.hom_ext _ _) (hT.hom_ext _ _)

/-- Contractibility of a mapping space is invariant under isomorphisms. -/
theorem trivialFibrations_homSpace_of_iso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌)
    (h : trivialFibrations (toUnit (homSpace X a b))) :
    trivialFibrations (toUnit (homSpace Y (f.app _ a) (f.app _ b))) := by
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  let g : homSpace X a b ⟶ homSpace Y (f.app _ a) (f.app _ b) :=
    pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
      (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
          simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
            lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
            comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
      (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
          simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
            lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])
  have : IsIso g := pullback.map_isIso _ _ _ _ _ _ _ _ _
  rw [show toUnit (homSpace Y (f.app _ a) (f.app _ b)) = inv g ≫ toUnit (homSpace X a b) from
    Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h

/-- `N(D)_*` is pointed: for a category `D` with a terminal object the identity of that object is
a zero object of `N(D)_*`. -/
theorem exists_isZeroVertex_pointedObjectCategory {T : D} (hT : IsTerminal T) :
    ∃ z, IsZeroVertex (pointedObjectCategory (nerve D) : SSet.{u}) z ∧
      (pointedObjectCategory.forget (nerve D)).app _ z = nerveEquiv.symm T := by
  have := isIso_pointedComparison (D := D)
  have hz := (isZeroVertex_nerve_iff_isZero _).2 (isZero_point hT)
  refine ⟨(pointedComparison (D := D)).app _
    (nerveEquiv.symm ((underToPointed hT).obj (Under.mk (𝟙 T)))), ⟨fun w ↦ ?_, fun w ↦ ?_⟩, ?_⟩
  · obtain ⟨w, rfl⟩ := ((isIso_iff_bijective ((pointedComparison (D := D)).app _)).1
      inferInstance).2 w
    exact trivialFibrations_homSpace_of_iso _ _ _ (hz.1 w)
  · obtain ⟨w, rfl⟩ := ((isIso_iff_bijective ((pointedComparison (D := D)).app _)).1
      inferInstance).2 w
    exact trivialFibrations_homSpace_of_iso _ _ _ (hz.2 w)
  · change (evalAt (nerve D) (stdSimplex.obj₀Equiv.symm 1)).app _
        (arrowsToFun.app _ _) = _
    rw [evalAt_app_eq_homOfVertex_app, homOfVertex, show yonedaEquiv.symm (arrowsToFun.app _ _) =
      yonedaEquiv.symm _ ≫ arrowsToFun (D := D) from (yonedaEquiv_symm_comp _ _).symm,
      arrowsToFun, uncurry_natural_left, uncurry_curry]
    exact nerveEquiv.injective rfl

end PointedNerve

/-! ### Prespectrum objects -/

section Prespectrum

variable {C : SSet.{u}}

/-- The value `X(i)` of a diagram `X` on the nerve of a preorder is the image of `X` under the
evaluation functor `Fun(N(I), C) ⟶ C` at `i`. -/
theorem gridValue_eq_evalAt_app {I : Type} [Preorder I]
    (X : ((ihom (nerve (ULift.{u} I))).obj C) _⦋0⦌) (i : I) :
    gridValue C X i = (evalAt C (gridVertex i)).app _ X :=
  (evalAt_app_eq_homOfVertex_app X _).symm

/-- A functor `p : N(ℤ × ℤ) ⟶ C` is a vertex of `PSp(C)` exactly when its values `p(i, j)` off
the diagonal are zero objects of `C`. -/
theorem diagramVertex_mem_prespectrumObjects_iff (p : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C) :
    diagramVertex p ∈ (prespectrumObjects C).obj (op ⦋0⦌) ↔
      ∀ i j : ℤ, i ≠ j → IsZeroVertex C (p.app _ (gridVertex (i, j))) := by
  rw [prespectrumObjects, vertex_mem_fullSubcomplex_iff_pred]
  simp only [gridValue, homOfVertex_diagramVertex_eq]

/-- Every vertex of `PSp(C)` is the vertex of a functor `N(ℤ × ℤ) ⟶ C`, its map, and the values
of that map off the diagonal are zero objects. -/
theorem mem_prespectrumObjects_iff (X : ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C) _⦋0⦌) :
    X ∈ (prespectrumObjects C).obj (op ⦋0⦌) ↔
      ∀ i j : ℤ, i ≠ j → IsZeroVertex C ((homOfVertex X).app _ (gridVertex (i, j))) := by
  rw [prespectrumObjects, vertex_mem_fullSubcomplex_iff_pred]

/-- `PSp(C)` is full in `Fun(N(ℤ × ℤ), C)`: a simplex lies in it as soon as its vertices do. -/
theorem simplex_mem_prespectrumObjects_iff {n : SimplexCategoryᵒᵖ}
    (σ : ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C).obj n) :
    σ ∈ (prespectrumObjects C).obj n ↔ ∀ f : ⦋0⦌ ⟶ n.unop,
      ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C).map f.op σ ∈
        (prespectrumObjects C).obj (op ⦋0⦌) := by
  simp only [prespectrumObjects, vertex_mem_fullSubcomplex_iff_pred]
  exact Iff.rfl

/-- A prespectrum object can only exist in a simplicial set with a zero object. -/
theorem exists_isZeroVertex_of_mem_prespectrumObjects
    {X : ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C) _⦋0⦌}
    (h : X ∈ (prespectrumObjects C).obj (op ⦋0⦌)) : ∃ z, IsZeroVertex C z :=
  ⟨_, (mem_prespectrumObjects_iff X).1 h 0 1 zero_ne_one⟩

variable {D : Type u} [SmallCategory D]

/-- In the nerve of a category `D`, the value at `(i, j)` of the diagram named by a functor
`F : ℤ × ℤ ⥤ D` is the vertex of `F(i, j)`; in particular its diagonal values are the objects
`F(m, m)`. -/
theorem gridValue_diagramVertex_nerveMap (F : ULift.{u} (ℤ × ℤ) ⥤ D) (p : ℤ × ℤ) :
    gridValue (nerve D) (diagramVertex (nerveMap F)) p = nerveEquiv.symm (F.obj ⟨p⟩) :=
  (gridValue_eq_evalAt_app _ _).trans (evalAt_app_diagramVertex_nerveMap F ⟨p⟩)

/-- In the nerve of a category `D`, a functor `F : ℤ × ℤ ⥤ D` names a prespectrum object exactly
when `F(i, j)` is a zero object of `D` for all `i ≠ j`. -/
theorem functor_mem_prespectrumObjects_iff (F : ULift.{u} (ℤ × ℤ) ⥤ D) :
    diagramVertex (nerveMap F) ∈ (prespectrumObjects (nerve D)).obj (op ⦋0⦌) ↔
      ∀ i j : ℤ, i ≠ j → IsZero (F.obj ⟨(i, j)⟩) := by
  rw [prespectrumObjects, vertex_mem_fullSubcomplex_iff_pred]
  simp only [gridValue_eq_evalAt_app]
  exact forall₃_congr fun i j _ ↦ isZeroVertex_evalAt_diagramVertex_nerveMap_iff F ⟨(i, j)⟩

/-- Spectrum objects are prespectrum objects: in the nerve of a category with a zero object, the
full simplicial subset `SSet.stabilization` of spectrum objects, whose values off the diagonal
are final objects, lies in `PSp`. -/
theorem stabilization_le_prespectrumObjects_nerve [HasZeroObject D] :
    stabilization (nerve D) ≤ prespectrumObjects (nerve D) := by
  intro n σ hσ
  rw [simplex_mem_prespectrumObjects_iff]
  intro f
  rw [mem_prespectrumObjects_iff]
  intro i j hij
  have h : IsHomTerminal (nerve D) ((homOfVertex
      (((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj (nerve D)).map f.op σ)).app _
        (gridVertex (i, j))) := (hσ f).1 i j hij
  generalize (homOfVertex (((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj (nerve D)).map f.op σ)).app _
    (gridVertex (i, j)) = z at h ⊢
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨ht⟩ := (isHomTerminal_nerve_iff_isTerminal x).1 h
  exact (isZeroVertex_nerve_iff_isZero x).2
    ((isZero_zero D).of_iso (ht.uniqueUpToIso (isZero_zero D).isTerminal))

/-- Abelian groups: the diagram on the grid with value `ℤ` at the points of `s`, zero elsewhere
and zero transition maps is a prespectrum object of `N(Ab)` exactly when `s` lies on the
diagonal. -/
theorem supportedGridVertex_mem_prespectrumObjects_iff (s : ℤ × ℤ → Prop) :
    supportedGridVertex s ∈
        (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))).obj (op ⦋0⦌) ↔
      ∀ i j : ℤ, s (i, j) → i = j := by
  rw [supportedGridVertex, functor_mem_prespectrumObjects_iff]
  simp only [isZero_supportedGridDiagram_obj_iff]
  exact forall₂_congr fun i j ↦ not_imp_not

/-- A prespectrum object of abelian groups that is not zero: `ℤ` in every diagonal spot `(m, m)`,
zero off the diagonal. -/
theorem diagonal_mem_prespectrumObjects :
    supportedGridVertex (fun p ↦ p.1 = p.2) ∈
      (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))).obj (op ⦋0⦌) :=
  (supportedGridVertex_mem_prespectrumObjects_iff _).2 fun _ _ h ↦ h

/-- The diagonal values `X_m = X(m, m)` of that prespectrum object are not zero objects. -/
theorem not_isZeroVertex_gridValue_diagonal (m : ℤ) :
    ¬ IsZeroVertex (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
      (gridValue (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
        (supportedGridVertex (fun p ↦ p.1 = p.2)) (m, m)) := fun h ↦ by
  rw [gridValue_eq_evalAt_app] at h
  exact (isZeroVertex_evalAt_supportedGridVertex_iff _ (m, m)).1 h rfl

/-- The zero diagram of abelian groups is a prespectrum object. -/
theorem zero_mem_prespectrumObjects :
    supportedGridVertex (fun _ ↦ False) ∈
      (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))).obj (op ⦋0⦌) :=
  (supportedGridVertex_mem_prespectrumObjects_iff _).2 fun _ _ h ↦ h.elim

/-- The diagram with `ℤ` at every point of the grid is not a prespectrum object. -/
theorem constant_not_mem_prespectrumObjects :
    supportedGridVertex (fun _ ↦ True) ∉
      (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))).obj (op ⦋0⦌) := fun h ↦
  zero_ne_one ((supportedGridVertex_mem_prespectrumObjects_iff _).1 h 0 1 trivial)

/-- A diagram with `ℤ` at the point `(1, 0)` below the diagonal is not a prespectrum object. -/
theorem below_diagonal_not_mem_prespectrumObjects :
    supportedGridVertex (fun p ↦ p = (1, 0)) ∉
      (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))).obj (op ⦋0⦌) := fun h ↦
  one_ne_zero ((supportedGridVertex_mem_prespectrumObjects_iff _).1 h 1 0 rfl)

/-- A diagram with `ℤ` at the point `(0, 1)` above the diagonal is not a prespectrum object. -/
theorem above_diagonal_not_mem_prespectrumObjects :
    supportedGridVertex (fun p ↦ p = (0, 1)) ∉
      (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))).obj (op ⦋0⦌) := fun h ↦
  zero_ne_one ((supportedGridVertex_mem_prespectrumObjects_iff _).1 h 0 1 rfl)

/-- The nerve of the order `0 < 1` has an initial and a final object but no zero object, so it
has no prespectrum objects. -/
theorem not_mem_prespectrumObjects_nerve_fin_two
    (X : ((ihom (nerve (ULift.{0} (ℤ × ℤ)))).obj (nerve (Fin 2))) _⦋0⦌) :
    X ∉ (prespectrumObjects (nerve (Fin 2))).obj (op ⦋0⦌) := by
  intro h
  obtain ⟨z, hz⟩ := exists_isZeroVertex_of_mem_prespectrumObjects h
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective z
  have hx := (isZeroVertex_nerve_iff_isZero x).1 hz
  exact absurd ((leOfHom (hx.from_ 1)).trans (leOfHom (hx.to_ 0))) (by decide)

end Prespectrum

/-! ### Spectra -/

section Spectra

/-- The diagram that is everywhere the one vertex `z`. -/
noncomputable def constantDiagram (z : infinityCategoryOfPointedSpaces.{u} _⦋0⦌) :
    ((ihom (nerve (ULift.{u + 1} (ℤ × ℤ)))).obj infinityCategoryOfPointedSpaces.{u}) _⦋0⦌ :=
  diagramVertex (SSet.const z)

/-- The values of a constant diagram are its vertex. -/
theorem homOfVertex_constantDiagram_app (z : infinityCategoryOfPointedSpaces.{u} _⦋0⦌)
    (v : (nerve (ULift.{u + 1} (ℤ × ℤ))) _⦋0⦌) :
    (homOfVertex (constantDiagram z)).app _ v = z := by
  rw [constantDiagram, homOfVertex_diagramVertex_eq, SSet.const_app_vertex]

/-- A diagram constant at a zero object of pointed spaces is a spectrum. -/
theorem constantDiagram_mem_infinityCategoryOfSpectra
    {z : infinityCategoryOfPointedSpaces.{u} _⦋0⦌}
    (hz : IsZeroVertex infinityCategoryOfPointedSpaces.{u} z) :
    constantDiagram z ∈
      (stabilization infinityCategoryOfPointedSpaces.{u}).obj (op ⦋0⦌) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have : infinityCategoryOfPointedSpaces.{u}.Quasicategory := fullSubcomplex_isQuasicategory _
  rw [stabilization, vertex_mem_fullSubcomplex_iff_pred]
  refine ⟨fun i j _ ↦ (homOfVertex_constantDiagram_app z _).symm ▸ hz.2, fun i ↦ ?_⟩
  rw [constantDiagram, homOfVertex_diagramVertex_eq]
  let s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfPointedSpaces.{u} := SSet.const z
  exact ⟨_, _, _, _, _, _, _, _, _, (unitSquareTriangle 0 1).map s, (unitSquareTriangle 1 0).map s,
    rfl, rfl, InfinityCat.isPullbackSquare_map_of_isHomTerminal s fun a b ↦
      (SSet.const_app_vertex z (unitSquareVertex a b)).symm ▸ hz.2⟩

/-- The `∞`-category of spectra is a quasicategory. -/
theorem quasicategory_infinityCategoryOfSpectra :
    infinityCategoryOfSpectra.{u}.Quasicategory := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have : infinityCategoryOfPointedSpaces.{u}.Quasicategory := fullSubcomplex_isQuasicategory _
  exact fullSubcomplex_isQuasicategory _

/-- A zero spectrum, all of whose values are the base point. -/
theorem exists_isZeroVertex_homOfVertex_eq_infinityCategoryOfSpectra :
    ∃ E : infinityCategoryOfSpectra.{u} _⦋0⦌, IsZeroVertex infinityCategoryOfSpectra.{u} E ∧
      ∀ v, (homOfVertex E.1).app _ v =
        InfinityCat.constPointedObject (C := infinityCategoryOfSpaces.{u}) isHomTerminal_pt := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have : infinityCategoryOfPointedSpaces.{u}.Quasicategory := fullSubcomplex_isQuasicategory _
  have hz := InfinityCat.isZeroVertex_constPointedObject
    (C := infinityCategoryOfSpaces.{u}) isHomTerminal_pt
  refine ⟨⟨_, constantDiagram_mem_infinityCategoryOfSpectra hz⟩, ?_,
    fun v ↦ homOfVertex_constantDiagram_app _ v⟩
  refine (SSet.isFullInclusion_fullSubcomplex
    (X := (ihom (nerve (ULift.{u + 1} (ℤ × ℤ)))).obj infinityCategoryOfPointedSpaces.{u})
    _).isZeroVertex_of_app
    (InfinityCat.isZeroVertex_of_evalAt fun k ↦ ?_)
  change IsZeroVertex _ ((evalAt _ k).app _ (diagramVertex (SSet.const _)))
  rw [evalAt_app_diagramVertex, SSet.const_app_vertex]
  exact hz

/-- The `∞`-category of spectra has a zero object; that of spaces has none. -/
theorem exists_isZeroVertex_infinityCategoryOfSpectra :
    ∃ E : infinityCategoryOfSpectra.{u} _⦋0⦌, IsZeroVertex infinityCategoryOfSpectra.{u} E := by
  obtain ⟨E, hE, -⟩ := exists_isZeroVertex_homOfVertex_eq_infinityCategoryOfSpectra.{u}
  exact ⟨E, hE⟩

/-- The values of a spectrum off the diagonal are final pointed spaces. -/
theorem isHomTerminal_of_infinityCategoryOfSpectra (E : infinityCategoryOfSpectra.{u} _⦋0⦌)
    {i j : ℤ} (h : i ≠ j) :
    IsHomTerminal infinityCategoryOfPointedSpaces.{u}
      (gridValue infinityCategoryOfPointedSpaces.{u} E.1 (i, j)) :=
  ((vertex_mem_fullSubcomplex_iff_pred _ _).1 E.2).1 i j h

/-- The diagram constant at the `0`-sphere is not a spectrum: it is not final off the diagonal. -/
theorem exists_not_mem_infinityCategoryOfSpectra :
    ∃ X : ((ihom (nerve (ULift.{u + 1} (ℤ × ℤ)))).obj infinityCategoryOfPointedSpaces.{u}) _⦋0⦌,
      X ∉ (stabilization infinityCategoryOfPointedSpaces.{u}).obj (op ⦋0⦌) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have : infinityCategoryOfPointedSpaces.{u}.Quasicategory := fullSubcomplex_isQuasicategory _
  refine ⟨constantDiagram zeroSphere.{u}, fun h ↦ ?_⟩
  rw [stabilization, vertex_mem_fullSubcomplex_iff_pred] at h
  have hs := h.1 0 1 zero_ne_one
  have hs : IsHomTerminal infinityCategoryOfPointedSpaces.{u} zeroSphere.{u} :=
    (congrArg (IsHomTerminal _) (homOfVertex_constantDiagram_app _ _)).mp hs
  have hb : IsHomTerminal infinityCategoryOfPointedSpaces.{u} (basepoint SmashProductSanity.basepointMem.{u}) :=
    (InfinityCat.isZeroVertex_constPointedObject isHomTerminal_pt).2
  have hs' := (InfinityCat.isStronglyFinal_iff_isHomTerminal _).2 hs
  have hb' := (InfinityCat.isStronglyFinal_iff_isHomTerminal _).2 hb
  obtain ⟨e⟩ := hb'.nonempty_edge zeroSphere.{u}
  exact SmashProductSanity.not_vertexIso_zeroSphere_basepoint
    (nonempty_hoIso_of_edge e (hs'.isInvertibleEdge hb' e))

end Spectra

end SSet.SpectrumSanity
