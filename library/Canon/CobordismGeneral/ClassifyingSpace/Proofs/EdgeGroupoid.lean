import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory

/-!
# The edge groupoid of a simplicial set

The free groupoid on the homotopy category of a simplicial set is left adjoint to the nerve of
groupoids. Homotopic maps induce isomorphic functors of edge groupoids, so weak homotopy
equivalences induce equivalences.

## Main definitions

* `CobordismGeneral.EdgeGroupoid X`: the edge groupoid.
* `CobordismGeneral.edgeMap f`, `CobordismGeneral.edgeLift g`: its functoriality and the functor
  transposed to a map into a nerve.

## Main results

* `CobordismGeneral.isEquivalence_edgeMap`: weak equivalences give equivalences.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat

noncomputable section

namespace CobordismGeneral

/-- The edge groupoid of a simplicial set: the value of `SSet.hoFunctor ⋙ Grpd.free`, the
free groupoid on its homotopy category, as a type. -/
abbrev EdgeGroupoid (X : SSet.{u}) : Type u := FreeGroupoid (SSet.hoFunctor.obj X)

variable {X Y Z : SSet.{u}}

/-- The functor of edge groupoids of a map. -/
def edgeMap (f : X ⟶ Y) : EdgeGroupoid X ⥤ EdgeGroupoid Y :=
  (SSet.hoFunctor ⋙ Grpd.free).map f

/-- The functor of edge groupoids of the identity is the identity. -/
theorem edgeMap_id : edgeMap (𝟙 X) = 𝟭 (EdgeGroupoid X) :=
  (SSet.hoFunctor ⋙ Grpd.free).map_id X

/-- The functor of edge groupoids of a composite is the composite. -/
theorem edgeMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) : edgeMap (f ≫ g) = edgeMap f ⋙ edgeMap g :=
  (SSet.hoFunctor ⋙ Grpd.free).map_comp f g

section Transpose

variable {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B]

/-- Functors out of the edge groupoid into a groupoid are the maps into its nerve. -/
def edgeHomEquiv (X : SSet.{u}) (A : Type u) [Groupoid.{u} A] :
    (EdgeGroupoid X ⥤ A) ≃ (X ⟶ nerve A) :=
  FreeGroupoid.functorEquiv.trans
    ((Functor.equivCatHom _ A).trans (nerveAdjunction.homEquiv X (Cat.of A)))

/-- The functor out of the edge groupoid transposed to a map into the nerve of a groupoid. -/
def edgeLift (g : X ⟶ nerve A) : EdgeGroupoid X ⥤ A :=
  (edgeHomEquiv X A).symm g

/-- Transposing commutes with functors of groupoids. -/
theorem edgeHomEquiv_comp (F : EdgeGroupoid X ⥤ A) (G : A ⥤ B) :
    edgeHomEquiv X B (F ⋙ G) = edgeHomEquiv X A F ≫ nerveMap G :=
  nerveAdjunction.homEquiv_naturality_right (FreeGroupoid.of _ ⋙ F).toCatHom G.toCatHom

/-- Transposing commutes with maps of simplicial sets. -/
theorem edgeHomEquiv_edgeMap_comp (f : X ⟶ Y) (F : EdgeGroupoid Y ⥤ A) :
    edgeHomEquiv X A (edgeMap f ⋙ F) = f ≫ edgeHomEquiv Y A F :=
  nerveAdjunction.homEquiv_naturality_left f (FreeGroupoid.of _ ⋙ F).toCatHom

variable (X) in
/-- A simplicial set maps to the nerve of its edge groupoid. -/
def edgeUnit : X ⟶ nerve (EdgeGroupoid X) := edgeHomEquiv X _ (𝟭 _)

/-- The object of the edge groupoid at a vertex. -/
def edgeVertex (v : X _⦋0⦌) : EdgeGroupoid X :=
  ((edgeUnit X).app (op ⦋0⦌) v : ComposableArrows (EdgeGroupoid X) 0).left

/-- A functor out of the edge groupoid is the transpose of its restriction. -/
theorem edgeLift_edgeUnit_comp (F : EdgeGroupoid X ⥤ A) :
    edgeLift (edgeUnit X ≫ nerveMap F) = F := by
  rw [edgeUnit, ← edgeHomEquiv_comp]
  exact (edgeHomEquiv X A).symm_apply_apply F

/-- The transpose restricts to the map. -/
theorem edgeUnit_comp_nerveMap_edgeLift (g : X ⟶ nerve A) :
    edgeUnit X ≫ nerveMap (edgeLift g) = g := by
  rw [edgeUnit, ← edgeHomEquiv_comp]
  exact (edgeHomEquiv X A).apply_symm_apply g

/-- Transposing commutes with a functor of groupoids. -/
theorem edgeLift_comp_nerveMap (g : X ⟶ nerve A) (F : A ⥤ B) :
    edgeLift (g ≫ nerveMap F) = edgeLift g ⋙ F := by
  rw [edgeLift, Equiv.symm_apply_eq, edgeHomEquiv_comp]
  exact congrArg (· ≫ nerveMap F) ((edgeHomEquiv X A).apply_symm_apply g).symm

/-- The transpose of a composite with a map of simplicial sets. -/
theorem edgeLift_comp (f : X ⟶ Y) (g : Y ⟶ nerve A) :
    edgeLift (f ≫ g) = edgeMap f ⋙ edgeLift g := by
  rw [edgeLift, Equiv.symm_apply_eq, edgeHomEquiv_edgeMap_comp]
  exact congrArg (f ≫ ·) ((edgeHomEquiv Y A).apply_symm_apply g).symm

/-- Transposes of isomorphic functors are homotopic. -/
theorem homotopyClass_edgeHomEquiv_eq {F G : EdgeGroupoid X ⥤ A} (τ : F ≅ G) :
    HomotopyClass.mk (edgeHomEquiv X A F) = HomotopyClass.mk (edgeHomEquiv X A G) := by
  have h (F : EdgeGroupoid X ⥤ A) : edgeHomEquiv X A F = edgeUnit X ≫ nerveMap F :=
    edgeHomEquiv_comp (𝟭 _) F
  rw [h, h]
  exact Quot.sound ⟨homotopyPrecomp (edgeUnit X) (nerveHomotopy τ.hom)⟩

end Transpose

/-- The two ends of a cylinder are joined by the vertical edges, naturally in the homotopy
category. -/
theorem nonempty_natTrans_hoFunctor_map_ι :
    Nonempty ((SSet.hoFunctor.map (SSet.ι₀ (X := X))).toFunctor ⟶
      (SSet.hoFunctor.map (SSet.ι₁ (X := X))).toFunctor) := by
  let e : SSet.Truncated.Edge (X := (SSet.truncation 2).obj (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.obj₀Equiv.symm 0) (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    { edge := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
      src_eq := SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl)
      tgt_eq := SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl) }
  exact ⟨SSet.Truncated.HomotopyCategory.mkNatTrans
    (fun x ↦ SSet.Truncated.HomotopyCategory.homMk ((SSet.Truncated.Edge.id x).tensor e))
    (fun x y d ↦ SSet.Truncated.HomotopyCategory.BinaryProduct.square d e)⟩

/-- Homotopic maps induce isomorphic functors of edge groupoids. -/
theorem nonempty_iso_edgeMap {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    Nonempty (edgeMap f ≅ edgeMap g) := by
  obtain ⟨τ⟩ := nonempty_natTrans_hoFunctor_map_ι (X := X)
  have α := Functor.whiskerRight τ
    ((SSet.hoFunctor.map H.h).toFunctor ⋙ FreeGroupoid.of (SSet.hoFunctor.obj Y))
  have h (i : X ⟶ X ⊗ Δ[1]) : FreeGroupoid.of _ ⋙ edgeMap (i ≫ H.h) =
      (SSet.hoFunctor.map i).toFunctor ⋙
        ((SSet.hoFunctor.map H.h).toFunctor ⋙ FreeGroupoid.of _) := by
    rw [edgeMap_comp]
    rfl
  have h₀ := h SSet.ι₀
  have h₁ := h SSet.ι₁
  rw [H.h₀] at h₀
  rw [H.h₁] at h₁
  exact ⟨FreeGroupoid.liftNatIso _ _ (eqToIso h₀ ≪≫
    NatIso.ofComponents (fun c ↦ (Groupoid.isoEquivHom _ _).symm (α.app c))
      (fun p ↦ α.naturality p) ≪≫ eqToIso h₁.symm)⟩

/-- Maps to the nerve of a groupoid in one homotopy class have isomorphic transposes. -/
theorem nonempty_iso_edgeLift {A : Type u} [Groupoid.{u} A] {f g : X ⟶ nerve A}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) : Nonempty (edgeLift f ≅ edgeLift g) := by
  have hA (f : X ⟶ nerve A) : edgeMap f ⋙ edgeLift (𝟙 (nerve A)) = edgeLift f :=
    (edgeLift_comp f (𝟙 _)).symm.trans (congrArg edgeLift (Category.comp_id f))
  refine Relation.EqvGen.rec (motive := fun f g _ ↦ Nonempty (edgeLift f ≅ edgeLift g))
    (fun f g ⟨H⟩ ↦ ?_) (fun f ↦ ⟨Iso.refl _⟩) (fun _ _ _ ⟨τ⟩ ↦ ⟨τ.symm⟩)
    (fun _ _ _ _ _ ⟨τ⟩ ⟨τ'⟩ ↦ ⟨τ ≪≫ τ'⟩) (Quot.eqvGen_exact h)
  obtain ⟨τ⟩ := nonempty_iso_edgeMap H
  exact ⟨eqToIso (hA f).symm ≪≫ Functor.isoWhiskerRight τ _ ≪≫ eqToIso (hA g)⟩

/-- A weak homotopy equivalence induces an equivalence of edge groupoids. -/
theorem isEquivalence_edgeMap {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    (edgeMap f).IsEquivalence := by
  have : SSet.KanComplex (nerve (EdgeGroupoid X)) := kanComplex_nerve_of_groupoid _
  have : SSet.KanComplex (nerve (EdgeGroupoid Y)) := kanComplex_nerve_of_groupoid _
  obtain ⟨c, hc⟩ := (hf (nerve (EdgeGroupoid X))).2 (HomotopyClass.mk (edgeUnit X))
  obtain ⟨g, rfl⟩ := Quot.exists_rep c
  obtain ⟨τ⟩ := nonempty_iso_edgeLift (f := f ≫ g) (g := edgeUnit X) hc
  have hX : edgeLift (edgeUnit X) = 𝟭 (EdgeGroupoid X) := (edgeHomEquiv X _).symm_apply_apply _
  rw [edgeLift_comp, hX] at τ
  have key : HomotopyClass.mk (edgeHomEquiv Y _ (edgeLift g ⋙ edgeMap f)) =
      HomotopyClass.mk (edgeHomEquiv Y (EdgeGroupoid Y) (𝟭 _)) := by
    refine (hf (nerve (EdgeGroupoid Y))).1 ?_
    change HomotopyClass.mk (f ≫ _) = HomotopyClass.mk (f ≫ _)
    rw [← edgeHomEquiv_edgeMap_comp, ← edgeHomEquiv_edgeMap_comp]
    exact homotopyClass_edgeHomEquiv_eq ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight τ _ ≪≫ (edgeMap f).leftUnitor ≪≫ (edgeMap f).rightUnitor.symm)
  obtain ⟨σ⟩ := nonempty_iso_edgeLift key
  simp only [edgeLift, Equiv.symm_apply_apply] at σ
  exact (CategoryTheory.Equivalence.mk _ _ τ.symm σ).isEquivalence_functor

end CobordismGeneral
