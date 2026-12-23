import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos
import Canon.Lemmas.AdditionalLemmas.Cosmos.HoEquivalence
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Products with an object on functor spaces

The map `Fun(X, Z) ⟶ Fun(A × X, A × Z)` of a simplicial category with simplicially enriched
products is given by its two components.  The functor of maps out of an object takes it to the
same map for simplicial sets, where it goes with evaluation to the uncurrying of internal homs.

## Main definitions and results

* `AdditionalLemmas.Cosmos.toProd`, `isIso_toProd`: functor spaces of a product are products.
* `AdditionalLemmas.Cosmos.tensorLeftIhom`: the map for simplicial sets, with `tensorLeftSHom_sSet`.
* `AdditionalLemmas.Cosmos.tensorLeftSHom_comp_repMap`: the functor of maps out of an object keeps it.
-/

universe v u

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory Opposite
  CartesianMonoidalCategory MonoidalClosed InfinityCosmos

namespace AdditionalLemmas.Cosmos

section General

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [CartesianMonoidalCategory C]

/-- The first component of `A × −` on functor spaces is the constant map at the projection. -/
theorem tensorLeftSHom_fst (A : C) {X Z : C}
    (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone (BinaryFan.mk (fst A Z) (snd A Z)))) :
    tensorLeftSHom A h ≫ eHomWhiskerLeft SSet (A ⊗ X) (fst A Z) =
      toUnit _ ≫ eHomEquiv SSet (fst A X) :=
  h.fac _ ⟨.left⟩

/-- The second component of `A × −` on functor spaces is composition with the projection. -/
theorem tensorLeftSHom_snd (A : C) {X Z : C}
    (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone (BinaryFan.mk (fst A Z) (snd A Z)))) :
    tensorLeftSHom A h ≫ eHomWhiskerLeft SSet (A ⊗ X) (snd A Z) =
      eHomWhiskerRight SSet (snd A X) Z :=
  h.fac _ ⟨.right⟩

/-- The map from the functor space into a product to the product of the functor spaces. -/
noncomputable abbrev toProd (S A X : C) : sHom S (A ⊗ X) ⟶ sHom S A ⊗ sHom S X :=
  lift (eHomWhiskerLeft SSet S (fst A X)) (eHomWhiskerLeft SSet S (snd A X))

/-- Maps into the functor space of a simplicially enriched product are given by their
components. -/
theorem sHom_tensor_ext {S A X : C}
    (h : IsLimit ((eCoyoneda SSet S).mapCone (BinaryFan.mk (fst A X) (snd A X)))) {T : SSet.{v}}
    {f g : T ⟶ sHom S (A ⊗ X)}
    (h₁ : f ≫ eHomWhiskerLeft SSet S (fst A X) = g ≫ eHomWhiskerLeft SSet S (fst A X))
    (h₂ : f ≫ eHomWhiskerLeft SSet S (snd A X) = g ≫ eHomWhiskerLeft SSet S (snd A X)) : f = g := by
  apply h.hom_ext
  rintro ⟨⟨⟩⟩
  · exact h₁
  · exact h₂

/-- For a simplicially enriched product that map is an isomorphism. -/
theorem isIso_toProd {S A X : C}
    (h : IsLimit ((eCoyoneda SSet S).mapCone (BinaryFan.mk (fst A X) (snd A X)))) :
    IsIso (toProd S A X) := by
  obtain ⟨l, h₁, h₂⟩ : ∃ l : sHom S A ⊗ sHom S X ⟶ sHom S (A ⊗ X),
      l ≫ eHomWhiskerLeft SSet S (fst A X) = fst _ _ ∧
        l ≫ eHomWhiskerLeft SSet S (snd A X) = snd _ _ :=
    let c : Cone (pair A X ⋙ eCoyoneda SSet S) :=
      ⟨sHom S A ⊗ sHom S X, mapPair (fst (sHom S A) (sHom S X)) (snd (sHom S A) (sHom S X))⟩
    ⟨h.lift c, h.fac c ⟨.left⟩, h.fac c ⟨.right⟩⟩
  refine ⟨l, sHom_tensor_ext h ?_ ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩ <;>
    simp [h₁, h₂]

/-- `A × −` on internal homs of simplicial sets. -/
noncomputable abbrev tensorLeftIhom (A X Z : SSet.{v}) :
    (ihom X).obj Z ⟶ (ihom (A ⊗ X)).obj (A ⊗ Z) :=
  curry ((α_ A X _).hom ≫ A ◁ (ihom.ev X).app Z)

/-- The two components of `A × −` on internal homs of simplicial sets. -/
theorem tensorLeftIhom_comp_fst_snd (A X Z : SSet.{v}) :
    tensorLeftIhom A X Z ≫ (ihom (A ⊗ X)).map (fst A Z) =
        toUnit ((ihom X).obj Z) ≫ curry' (fst A X) ∧
      tensorLeftIhom A X Z ≫ (ihom (A ⊗ X)).map (snd A Z) = (pre (snd A X)).app Z := by
  refine ⟨?_, ?_⟩
  · rw [← curry_natural_right, curry', ← curry_natural_left]
    congr 1
  · rw [← curry_natural_right]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre]
    have : (α_ A X ((ihom X).obj Z)).hom ≫ snd A _ = snd A X ▷ _ := by
      ext <;> simp
    rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, this]

/-- The products of simplicial sets are simplicially enriched. -/
theorem isEnrichedLimit_sSet_prod (A X : SSet.{v}) :
    IsEnrichedLimit (BinaryFan.mk (fst A X) (snd A X)) where
  isLimit := ⟨tensorProductIsBinaryProduct A X⟩
  isLimit_eCoyoneda Y := ⟨isLimitOfPreserves (ihom Y) (tensorProductIsBinaryProduct A X)⟩

/-- For simplicial sets, `A × −` on functor spaces is `A × −` on internal homs. -/
theorem tensorLeftSHom_sSet (A X Z : SSet.{v})
    (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone (BinaryFan.mk (fst A Z) (snd A Z)))) :
    tensorLeftSHom A h = tensorLeftIhom A X Z := by
  have hpre : eHomWhiskerRight SSet.{v} (snd A X) Z = (pre (snd A X)).app Z := by
    ext n x
    apply Functor.functorHom_ext
    intro m t
    ext a
    change (x.app m t) ((snd A X).app m a) = (x.app m (t ≫ 𝟙 m)) ((snd A X).app m a)
    rw [Category.comp_id]
  obtain ⟨h₁, h₂⟩ := tensorLeftIhom_comp_fst_snd A X Z
  exact sHom_tensor_ext h ((tensorLeftSHom_fst A h).trans h₁.symm)
    ((tensorLeftSHom_snd A h).trans (hpre.trans h₂.symm))

/-- The functor of maps out of `S` takes `A × −` to `A × −`. -/
theorem tensorLeftSHom_comp_repMap (S A : C) {X E : C}
    (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone (BinaryFan.mk (fst A E) (snd A E)))) :
    tensorLeftSHom A h ≫ repMap S (A ⊗ X) (A ⊗ E) ≫ (ihom _).map (toProd S A E) =
      repMap S X E ≫ tensorLeftIhom (sHom S A) (sHom S X) (sHom S E) ≫
        (pre (toProd S A X)).app _ := by
  have key {T P Q D : SSet.{v}} {f g : D ⟶ (ihom T).obj (P ⊗ Q)}
      (h₁ : f ≫ (ihom T).map (fst P Q) = g ≫ (ihom T).map (fst P Q))
      (h₂ : f ≫ (ihom T).map (snd P Q) = g ≫ (ihom T).map (snd P Q)) : f = g := by
    apply uncurry_injective
    apply CartesianMonoidalCategory.hom_ext
    · rw [← uncurry_natural_right, h₁, uncurry_natural_right]
    · rw [← uncurry_natural_right, h₂, uncurry_natural_right]
  have hpre {T T' P Q : SSet.{v}} (f : T ⟶ T') (g : P ⟶ Q) :
      (pre f).app P ≫ (ihom T).map g = (ihom T').map g ≫ (pre f).app Q := by simp
  obtain ⟨t₁, t₂⟩ := tensorLeftIhom_comp_fst_snd (sHom S A) (sHom S X)
    (sHom S E)
  apply key
  · simp only [Category.assoc, ← Functor.map_comp, lift_fst]
    rw [repMap_natural_right, ← Category.assoc (tensorLeftSHom A h),
      tensorLeftSHom_fst, Category.assoc, eHomEquiv_comp_repMap, hpre,
      reassoc_of% t₁, curry', curry_pre_app, rightUnitor_naturality_assoc, lift_fst,
      ← Category.assoc (repMap S X E), toUnit_unique (repMap S X E ≫ toUnit _) (toUnit _)]
    rfl
  · simp only [Category.assoc, ← Functor.map_comp, lift_snd]
    rw [repMap_natural_right, ← Category.assoc (tensorLeftSHom A h),
      tensorLeftSHom_snd, hpre, reassoc_of% t₂, ← NatTrans.comp_app,
      ← pre_map, lift_snd, repMap_natural_left]

/-- `A × −` followed by the uncurrying of `e` is `e` followed by uncurrying. -/
theorem tensorLeftIhom_comp_uncurry (A X : SSet.{v}) {E B : SSet.{v}} (e : E ⟶ (ihom A).obj B) :
    tensorLeftIhom A X E ≫ (ihom (A ⊗ X)).map (uncurry e) =
      (ihom X).map e ≫ ihomUncurry A X B := by
  rw [ihomUncurry, ← curry_natural_left, ← curry_natural_right, uncurry_eq]
  congr 1

/-- Composition with homotopic maps of simplicial sets gives homotopic maps. -/
theorem homotopic_ihom_map (T : SSet.{v}) {P Q : SSet.{v}} {f g : P ⟶ Q} (h : Homotopic f g) :
    Homotopic ((ihom T).map f) ((ihom T).map g) :=
  h.of_map (repMap T P Q) (eHomEquiv_comp_repMap T f) (eHomEquiv_comp_repMap T g)

/-- Composition with an equivalence of simplicial sets is an equivalence. -/
theorem isHoEquivalence_ihom_map (T : SSet.{v}) {P Q : SSet.{v}} {f : P ⟶ Q}
    (h : IsHoEquivalence f) : IsHoEquivalence ((ihom T).map f) := by
  obtain ⟨g, h₁, h₂⟩ := h
  refine ⟨(ihom T).map g, ?_, ?_⟩
  · have := homotopic_ihom_map T h₁
    rwa [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at this
  · have := homotopic_ihom_map T h₂
    rwa [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at this

/-- Homotopic maps of simplicial sets take a vertex to vertices that are isomorphic in the homotopy
category. -/
theorem vertexIso_of_homotopic {P Q : SSet.{v}} {f g : P ⟶ Q} (h : Homotopic f g) (x : P _⦋0⦌) :
    Q.VertexIso (f.app _ x) (g.app _ x) := by
  let φ : (ihom P).obj Q ⟶ Q :=
    lift (toUnit _ ≫ P.unitHomEquiv.symm x) (𝟙 _) ≫ (ihom.ev P).app Q
  have hφ (k : P ⟶ Q) : φ.app (op ⦋0⦌) (homEquiv' P Q k) = k.app _ x := by
    have : curry' k ≫ φ = P.unitHomEquiv.symm x ≫ k := by
      have h₁ : curry' k ≫ lift (toUnit _ ≫ P.unitHomEquiv.symm x) (𝟙 _) =
          lift (P.unitHomEquiv.symm x) (𝟙 _) ≫ P ◁ curry' k := by
        ext1 <;> simp
      rw [reassoc_of% h₁, whiskerLeft_curry'_ihom_ev_app]
      simp
    have h₂ := congrArg Q.unitHomEquiv this
    exact h₂.trans (congrArg (k.app _) (P.unitHomEquiv.apply_symm_apply x))
  have := SSet.nonempty_hoIso_map φ h
  rwa [hφ, hφ] at this

end General

end AdditionalLemmas.Cosmos
