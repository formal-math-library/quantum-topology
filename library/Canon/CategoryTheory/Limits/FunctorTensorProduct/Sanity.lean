import Canon.CategoryTheory.Limits.FunctorTensorProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

universe u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory Opposite MonoidalCategory

namespace CategoryTheory.Limits

section Degenerate

variable {A : Type u₁} [Category.{v₁} A] {V : Type u₂} [Category.{v₂} V]
  {M : Type u₃} [Category.{v₃} M] {N : Type u₄} [Category.{v₄} N]

/-- Over an empty indexing category the functor tensor product is an initial object.
Catalogue: ht-def-functor-tensor-product-coend-2. -/
theorem functorTensorProduct_isInitial_of_isEmpty [IsEmpty A] (T : V ⥤ M ⥤ N) (F : Aᵒᵖ ⥤ V)
    (G : A ⥤ M) [HasCoend (functorTensorProductDiagram T F G)] :
    Nonempty (IsInitial (functorTensorProduct T F G)) :=
  ⟨IsInitial.ofUniqueHom
    (fun _ => coend.desc (fun j => isEmptyElim j) (by intro i; exact isEmptyElim i))
    (fun _ _ => coend.hom_ext (fun j => isEmptyElim j))⟩

/-- Over an empty indexing category the functor cotensor product is a terminal object.
Catalogue: ht-def-functor-cotensor-product-end. -/
theorem functorCotensorProduct_isTerminal_of_isEmpty [IsEmpty A] (P : Vᵒᵖ ⥤ M ⥤ N)
    (G : A ⥤ V) (F : A ⥤ M) [HasEnd (functorCotensorProductDiagram P G F)] :
    Nonempty (IsTerminal (functorCotensorProduct P G F)) :=
  ⟨IsTerminal.ofUniqueHom
    (fun _ => end_.lift (fun j => isEmptyElim j) (by intro i; exact isEmptyElim i))
    (fun _ _ => end_.hom_ext (fun j => isEmptyElim j))⟩

end Degenerate

section Types

variable {A : Type u} [SmallCategory A] (G : A ⥤ Type u)

/-- The cowedge exhibiting `colim G` as `∗ ⊗_A G` in `Type`, with `⊗ = ×` and the constant
weight at the point. -/
noncomputable abbrev constWeightCowedge :
    Cowedge (functorTensorProductDiagram (curriedTensor (Type u))
      ((Functor.const Aᵒᵖ).obj PUnit.{u + 1}) G) :=
  Cowedge.mk (colimit G) (fun j => ↾fun p => colimit.ι G j p.2) (by
    intro i j f
    ext ⟨_, x⟩
    change colimit.ι G i x = colimit.ι G j (G.map f x)
    simp only [colimit.w_apply])

/-- The cocone on `G` restricting a cowedge of the constant-weight diagram to `∗ × G j`. -/
noncomputable def constWeightCocone
    (E : Cowedge (functorTensorProductDiagram (curriedTensor (Type u))
      ((Functor.const Aᵒᵖ).obj PUnit.{u + 1}) G)) : Cocone G where
  pt := E.pt
  ι :=
    { app j := ↾fun x => E.π j (PUnit.unit, x)
      naturality i j f := by
        ext x
        have := types_congr_hom (Cowedge.condition E f)
          (⟨PUnit.unit, x⟩ : PUnit.{u + 1} × G.obj i)
        exact this.symm }

/-- `constWeightCowedge` is a coend. -/
noncomputable def constWeightCowedgeIsColimit : IsColimit (constWeightCowedge G) :=
  Multicofork.IsColimit.mk _
    (fun E => colimit.desc G (constWeightCocone G E))
    (fun E (j : A) => by
      ext ⟨⟨⟩, x⟩
      change colimit.desc G (constWeightCocone G E) (colimit.ι G j x) = E.π j (PUnit.unit, x)
      rw [colimit.ι_desc_apply]
      rfl)
    (fun E m hm => colimit.hom_ext (F := G) fun j => by
      ext x
      have := types_congr_hom (hm j) (⟨PUnit.unit, x⟩ : PUnit.{u + 1} × G.obj j)
      change m (colimit.ι G j x) = colimit.desc G (constWeightCocone G E) (colimit.ι G j x)
      rw [colimit.ι_desc_apply]
      exact this)

/-- With the constant weight at the terminal object and the cartesian product as the
bifunctor, the functor tensor product in `Type` is the colimit: `∗ ⊗_A G ≅ colim G`.
Catalogue: ht-def-functor-tensor-product-coend-2. -/
theorem functorTensorProduct_constPUnit_iso_colimit :
    Nonempty (functorTensorProduct (curriedTensor (Type u))
      ((Functor.const Aᵒᵖ).obj PUnit.{u + 1}) G ≅ colimit G) :=
  ⟨IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (constWeightCowedgeIsColimit G)⟩

/-- With the hom bifunctor `coyoneda`, the functor cotensor product `{G, F}^A` in `Type` is the
set of natural transformations `G ⟶ F` (Riehl, Exercise 1.2.8).
Catalogue: ht-def-functor-cotensor-product-end. -/
theorem functorCotensorProduct_coyoneda_equiv_natTrans (F : A ⥤ Type u) :
    Nonempty (functorCotensorProduct coyoneda G F ≃ (G ⟶ F)) := by
  let H := functorCotensorProductDiagram coyoneda G F
  let toEnd (α : G ⟶ F) : PUnit.{u + 1} ⟶ end_ H :=
    end_.lift (fun j => ↾fun _ => α.app j) (by
      intro i j f
      ext ⟨⟩
      exact (α.naturality f).symm)
  let fromEnd (x : end_ H) : G ⟶ F :=
    { app := fun j => end_.π H j x
      naturality := fun i j f => (types_congr_hom (end_.condition H f) x).symm }
  refine ⟨{ toFun := fromEnd
            invFun := fun α => toEnd α PUnit.unit
            left_inv := fun x => ?_
            right_inv := fun α => ?_ }⟩
  · have h : toEnd (fromEnd x) = ↾fun _ => x :=
      end_.hom_ext fun j => by
        ext ⟨⟩
        exact types_congr_hom (end_.lift_π _ _ j) PUnit.unit
    exact types_congr_hom h PUnit.unit
  · exact NatTrans.ext (funext fun j => types_congr_hom (end_.lift_π _ _ j) PUnit.unit)

end Types

section DiscreteBool

/-- Over the discrete category on `Bool`, with constant weight and constant functor at the
point and `⊗ = ×`, the functor tensor product is `∐_{b : Bool} ∗ × ∗`, which has two distinct
points (the coprojections of the two components, told apart by the cowedge `(b, ∗) ↦ b`). Fails
for a definition that takes a single fibre `F a ⊗ G a` (one point) or collapses the components.
Catalogue: ht-def-functor-tensor-product-coend-2. -/
theorem functorTensorProduct_constPUnit_discreteBool_nontrivial :
    Nontrivial (functorTensorProduct (curriedTensor Type)
      ((Functor.const (Discrete Bool)ᵒᵖ).obj PUnit.{1})
      ((Functor.const (Discrete Bool)).obj PUnit.{1})) := by
  let D := functorTensorProductDiagram (curriedTensor Type)
    ((Functor.const (Discrete Bool)ᵒᵖ).obj PUnit.{1})
    ((Functor.const (Discrete Bool)).obj PUnit.{1})
  let d : coend D ⟶ Bool := coend.desc (fun j => ↾fun _ => j.as) (by
    rintro ⟨i⟩ ⟨j⟩ g
    obtain rfl : i = j := Discrete.eq_of_hom g
    rfl)
  let t (b : Bool) : coend D :=
    coend.ι D (Discrete.mk b) ((PUnit.unit, PUnit.unit) : PUnit.{1} × PUnit.{1})
  have hd (b : Bool) : d (t b) = b :=
    types_congr_hom (coend.ι_desc (F := D) (fun j => ↾fun _ => j.as) _ (Discrete.mk b))
      ((PUnit.unit, PUnit.unit) : PUnit.{1} × PUnit.{1})
  exact ⟨⟨t true, t false, fun h =>
    absurd ((hd true).symm.trans ((congrArg d h).trans (hd false))) (by decide)⟩⟩

/-- Over the discrete category on `Bool`, with the hom bifunctor `coyoneda`, `G` constant
at the point and `F` constant at `Bool`, the functor cotensor product is
`∏_{b : Bool} (∗ ⟶ Bool) ≅ Bool × Bool`, so it has three pairwise distinct elements. Fails for a
definition that takes a single fibre `{G a, F a} = (∗ ⟶ Bool)` (two elements).
Catalogue: ht-def-functor-cotensor-product-end. -/
theorem functorCotensorProduct_coyoneda_discreteBool_three :
    ∃ x y z : functorCotensorProduct coyoneda ((Functor.const (Discrete Bool)).obj PUnit.{1})
      ((Functor.const (Discrete Bool)).obj Bool), x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  let H := functorCotensorProductDiagram coyoneda ((Functor.const (Discrete Bool)).obj PUnit.{1})
    ((Functor.const (Discrete Bool)).obj Bool)
  let e (s : Bool → Bool) : end_ H :=
    end_.lift (X := PUnit.{1}) (fun j =>
      (↾fun _ => (↾fun _ => s j.as : PUnit.{1} ⟶ Bool) : PUnit.{1} ⟶ (PUnit.{1} ⟶ Bool))) (by
      rintro ⟨i⟩ ⟨j⟩ g
      obtain rfl : i = j := Discrete.eq_of_hom g
      rfl) PUnit.unit
  let ev (b : Bool) (x : end_ H) : Bool := @id (PUnit.{1} ⟶ Bool) (end_.π H (Discrete.mk b) x) ()
  have he (s : Bool → Bool) (b : Bool) : ev b (e s) = s b :=
    types_congr_hom (types_congr_hom (end_.lift_π (F := H) _ _ (Discrete.mk b)) PUnit.unit)
      PUnit.unit
  have key (s s' : Bool → Bool) (b : Bool) (hb : s b ≠ s' b) : e s ≠ e s' := fun h =>
    hb ((he s b).symm.trans ((congrArg (ev b) h).trans (he s' b)))
  exact ⟨e id, e not, e fun _ => true, key id not true (by decide),
    key id (fun _ => true) false (by decide), key not (fun _ => true) true (by decide)⟩

end DiscreteBool

section Fin2

/-- Over the connected category `Fin 2` (one arrow `0 ⟶ 1`), with constant weight and
constant functor at the point and `⊗ = ×`, the functor tensor product is `colim ∗ = ∗`, a
subsingleton: the coequalizer of Riehl (4.1.1) glues the two summands along `0 ⟶ 1`. Fails for
the bare coproduct `∐_a F a ⊗ G a` without that coequalizer (one point per object).
Catalogue: ht-def-functor-tensor-product-coend-2. -/
theorem functorTensorProduct_constPUnit_fin2_subsingleton :
    Subsingleton (functorTensorProduct (curriedTensor Type)
      ((Functor.const (Fin 2)ᵒᵖ).obj PUnit.{1}) ((Functor.const (Fin 2)).obj PUnit.{1})) := by
  obtain ⟨e⟩ :=
    functorTensorProduct_constPUnit_iso_colimit ((Functor.const (Fin 2)).obj PUnit.{1})
  have h (z : colimit ((Functor.const (Fin 2)).obj PUnit.{1})) :
      z = colimit.ι ((Functor.const (Fin 2)).obj PUnit.{1}) 1 PUnit.unit := by
    obtain ⟨j, ⟨⟩, rfl⟩ := Types.jointly_surjective' z
    exact (types_congr_hom (colimit.w ((Functor.const (Fin 2)).obj PUnit.{1})
      (homOfLE (Fin.le_last j) : j ⟶ Fin.last 1)) PUnit.unit).symm
  exact ⟨fun x y => e.toEquiv.injective ((h _).trans (h _).symm)⟩

/-- Over the connected category `Fin 2`, with the hom bifunctor `coyoneda`, `G` constant
at the point and `F` constant at `Bool`, the functor cotensor product is the set of natural
transformations `∗ ⟶ Bool`, i.e. `Bool`, so it has at most two elements: the equalizer of Riehl
§4.3 forces the components at `0` and `1` to agree. Fails for the bare product `∏_d {G d, F d}`
without that equalizer (`Bool × Bool`, four elements).
Catalogue: ht-def-functor-cotensor-product-end. -/
theorem functorCotensorProduct_coyoneda_fin2_le_two :
    ∀ x y z : functorCotensorProduct coyoneda ((Functor.const (Fin 2)).obj PUnit.{1})
      ((Functor.const (Fin 2)).obj Bool), x = y ∨ x = z ∨ y = z := by
  obtain ⟨e⟩ := functorCotensorProduct_coyoneda_equiv_natTrans
    ((Functor.const (Fin 2)).obj PUnit.{1}) ((Functor.const (Fin 2)).obj Bool)
  have key (γ : (Functor.const (Fin 2)).obj PUnit.{1} ⟶ (Functor.const (Fin 2)).obj Bool)
      (j : Fin 2) (t : PUnit.{1}) : γ.app j t = γ.app 1 PUnit.unit :=
    (types_congr_hom (γ.naturality (homOfLE (Fin.le_last j) : j ⟶ Fin.last 1)) t).symm
  have hf : Function.Injective fun w => (e w).app 1 PUnit.unit := fun w w' hw =>
    e.injective (by ext j t; exact (key _ j t).trans (hw.trans (key _ j t).symm))
  have hb : ∀ p q r : Bool, p = q ∨ p = r ∨ q = r := by decide
  intro x y z
  rcases hb ((e x).app 1 PUnit.unit) ((e y).app 1 PUnit.unit) ((e z).app 1 PUnit.unit)
    with h | h | h
  exacts [Or.inl (hf h), Or.inr (Or.inl (hf h)), Or.inr (Or.inr (hf h))]

end Fin2

end CategoryTheory.Limits

namespace CategoryTheory

open Limits

section Density

variable {V : Type u₂} [Category.{v₂} V]

/-- Degenerate case: the identity functor is dense, every object being the colimit over the
terminal arrow `𝟙 Y` of the canonical diagram.
Catalogue: ht-def-dense-subcategory. -/
theorem Functor.isDense_id : (𝟭 V).IsDense where
  isDenseAt Y := ⟨IsColimit.ofIsoColimit
    (colimitOfDiagramTerminal (CostructuredArrow.mkIdTerminal (S := 𝟭 V) (Y := Y)) _)
    (Cocone.ext (Iso.refl _) fun j => by
      change (CostructuredArrow.mkIdTerminal.from j).left ≫ 𝟙 _ = 𝟙 _ ≫ j.hom
      rw [Category.comp_id, Category.id_comp]
      exact (Category.comp_id _).symm.trans
        (CostructuredArrow.w (CostructuredArrow.mkIdTerminal.from j)))⟩

/-- Degenerate case: the whole category is a dense subcategory of itself.
Catalogue: ht-def-dense-subcategory. -/
theorem ObjectProperty.top_ι_isDense : (⊤ : ObjectProperty V).ι.IsDense := by
  have := Functor.isDense_id (V := V)
  exact Functor.IsDense.of_iso (F := (ObjectProperty.topEquivalence V).functor ⋙ 𝟭 V)
    (Iso.refl _)

/-- Degenerate case: the empty subcategory of `Type u` is not dense, since density would make
the point the colimit of an empty diagram, i.e. initial, but there is no map from it to `∅`.
Catalogue: ht-def-dense-subcategory. -/
theorem ObjectProperty.not_bot_ι_isDense_type : ¬ (⊥ : ObjectProperty (Type u)).ι.IsDense := by
  intro h
  have : IsEmpty (CostructuredArrow (⊥ : ObjectProperty (Type u)).ι PUnit.{u + 1}) :=
    ⟨fun j => j.left.property⟩
  have hY := (⊥ : ObjectProperty (Type u)).ι.denseAt PUnit.{u + 1}
  let c : Cocone (CostructuredArrow.proj (⊥ : ObjectProperty (Type u)).ι PUnit.{u + 1} ⋙
      (⊥ : ObjectProperty (Type u)).ι) :=
    { pt := PEmpty.{u + 1}
      ι := { app := fun j => isEmptyElim j, naturality := fun j => isEmptyElim j } }
  exact (hY.desc c PUnit.unit).elim

end Density

/-- The full subcategory of representable simplicial sets (the essential image of the
Yoneda embedding `Δ → sSet`) is dense in `sSet`.
Catalogue: ht-def-dense-subcategory. -/
theorem essImage_yoneda_simplexCategory_isDense :
    (Functor.essImage (yoneda : SimplexCategory ⥤ SSet.{0})).ι.IsDense := by
  have : (yoneda : SimplexCategory ⥤ SSet.{0}).toEssImage.IsEquivalence := {}
  have h : ((yoneda : SimplexCategory ⥤ SSet.{0}).toEssImage ⋙
      (Functor.essImage (yoneda : SimplexCategory ⥤ SSet.{0})).ι).IsDense :=
    Functor.IsDense.of_iso (Functor.toEssImageCompι _).symm
  exact (Functor.IsDense.comp_left_iff_of_isEquivalence _ _).mp h

end CategoryTheory
