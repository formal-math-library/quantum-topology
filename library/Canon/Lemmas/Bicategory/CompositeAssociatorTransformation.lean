import Canon.Lemmas.Bicategory.CompositeAssociator
import Canon.Lemmas.Bicategory.IdentityTransformation
import Canon.Lemmas.Bicategory.TransformationCubes
import Canon.Lemmas.Bicategory.UnitsAlong

/-!
# The associator of composites of monoidal homomorphisms

A monoidal transformation with identities as components leads from one bracketing of a composite of
three monoidal homomorphisms to the other one.

## Main definitions and results

* `CategoryTheory.Bicategory.MonoidalHomomorphismData.assocMTD`: the transformation.
* `CategoryTheory.Bicategory.MonoidalHomomorphismData.isMonoidalTransformation_assocMTD`: it is
  monoidal.
* `CategoryTheory.Bicategory.MonoidalHomomorphismData.unitsAlong_assocMTD`: endomorphisms of the
  units correspond along it.
-/

universe w₀ w₁ w₂ w₃ v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

open CategoryTheory Bicategory SymBicatGeneral
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Squares

variable {C : Type*} [Bicategory C]

/-- Pasted squares that differ in their second ends. -/
theorem SquareComm.pasteNat_congr {a b c a' b' c' : C} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x : a ⟶ b} {y : b ⟶ c} {x' x'' : a' ⟶ b'} {y' y'' : b' ⟶ c'} {σ : u ≫ x' ≅ x ≫ v}
    {σ' : u ≫ x'' ≅ x ≫ v} {τ : v ≫ y' ≅ y ≫ w} {τ' : v ≫ y'' ≅ y ≫ w} {s : x' ⟶ x''}
    {t : y' ⟶ y''} (h : SquareComm σ σ' (𝟙 x) s) (k : SquareComm τ τ' (𝟙 y) t) :
    SquareComm (pasteNat σ τ) (pasteNat σ' τ') (𝟙 (x ≫ y)) (s ▷ y' ≫ x'' ◁ t) := by
  simpa using (h.whiskerRight τ).comp (k.whiskerLeft σ')

/-- Tensored squares that differ in their second ends. -/
theorem TensorAssociator.tensorNat_congr (T : TensorAssociator C) {a b a' b' c d c' d' : C}
    {u : a ⟶ a'} {u' : b ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {x : a ⟶ b} {x' x₂' : a' ⟶ b'}
    {y : c ⟶ d} {y' y₂' : c' ⟶ d'} {σ : u ≫ x' ≅ x ≫ u'} {σ₂ : u ≫ x₂' ≅ x ≫ u'}
    {τ : v ≫ y' ≅ y ≫ v'} {τ₂ : v ≫ y₂' ≅ y ≫ v'} (p : x' ≅ x₂') (q : y' ≅ y₂')
    (hσ : SquareComm σ σ₂ (𝟙 x) p.hom) (hτ : SquareComm τ τ₂ (𝟙 y) q.hom) :
    SquareComm (T.tensorNat σ τ) (T.tensorNat σ₂ τ₂) (𝟙 (T.tensorHom x y))
      (T.tensorHomIso p q).hom := by
  have h := T.tensorNat_squareComm hσ hτ
  have e : T.tensor.map₂ (𝟙 x ×ₘ 𝟙 y) = 𝟙 (T.tensorHom x y) := T.tensor.map₂_id _
  rw [e] at h
  exact h

/-- A square whose second end is replaced. -/
theorem SquareComm.whiskerLeftIso_trans {a b a' b' : C} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b}
    {x' x'' : a' ⟶ b'} (n : u ≫ x' ≅ x ≫ v) (c : x' ≅ x'') :
    SquareComm n (whiskerLeftIso u c.symm ≪≫ n) (𝟙 x) c.hom := by
  simp [SquareComm]

/-- The unit squares of two isomorphic 1-cells. -/
theorem SquareComm.unit_trans {a b : C} {x x' : a ⟶ b} (c : x ≅ x') :
    SquareComm (ρ_ x ≪≫ (λ_ x).symm).symm ((ρ_ x ≪≫ c) ≪≫ (λ_ x').symm).symm (𝟙 x) c.hom := by
  simp [SquareComm]

/-- The composition comparison joins the two bracketings of three squares. -/
theorem SquareComm.assoc_mapComp {D : Type*} [Bicategory D] (K : C ⥤ᵖ D) {p p' : D}
    {a a' b b' c c' : C} {u : p ⟶ p'} {v : a ⟶ a'} {v₁ : b ⟶ b'} {v₂ : c ⟶ c'} {x : p ⟶ K.obj a}
    {x' : p' ⟶ K.obj a'} {y : a ⟶ b} {y' : a' ⟶ b'} {z : b ⟶ c} {z' : b' ⟶ c'}
    (ρ : u ≫ x' ≅ x ≫ K.map v) (τ : v ≫ y' ≅ y ≫ v₁) (σ : v₁ ≫ z' ≅ z ≫ v₂)
    {σ' : K.map v₁ ≫ K.map z' ≅ K.map z ≫ K.map v₂} (hσ : σ' = K.mapSquare σ) :
    SquareComm (pasteNat ρ (K.mapSquare (pasteNat τ σ))) (pasteNat (pasteNat ρ (K.mapSquare τ)) σ')
      (whiskerLeftIso x (K.mapComp y z) ≪≫ (α_ _ _ _).symm).hom
      (whiskerLeftIso x' (K.mapComp y' z') ≪≫ (α_ _ _ _).symm).hom := by
  subst hσ
  exact ((SquareComm.mapComp_hom K τ σ).whiskerLeft ρ).comp (SquareComm.associator_inv _ _ _)

end Squares

/-- The identities from one bracketing of a composite of three homomorphisms to the other one. -/
def assocStrongTrans {A B C D : Type*} [Bicategory A] [Bicategory B] [Bicategory C] [Bicategory D]
    (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (K : C ⥤ᵖ D) :
    Pseudofunctor.StrongTrans ((F.comp G).comp K) (F.comp (G.comp K)) where
  app a := 𝟙 (K.obj (G.obj (F.obj a)))
  naturality f := idNat (K.map (G.map (F.map f)))
  naturality_naturality := (Pseudofunctor.StrongTrans.id ((F.comp G).comp K)).naturality_naturality
  naturality_id a := by
    have h := (Pseudofunctor.StrongTrans.id ((F.comp G).comp K)).naturality_id a
    have e : ((F.comp (G.comp K)).mapId a).hom = (((F.comp G).comp K).mapId a).hom := by
      change K.map₂ (G.map₂ (F.mapId a).hom) ≫ K.map₂ (G.mapId _).hom ≫ (K.mapId _).hom =
        K.map₂ (G.map₂ (F.mapId a).hom ≫ (G.mapId _).hom) ≫ (K.mapId _).hom
      simp
    exact (congrArg (fun t => (idNat (K.map (G.map (F.map (𝟙 a))))).hom ≫ 𝟙 _ ◁ t) e).trans h
  naturality_comp {a b c} f g := by
    have h := (Pseudofunctor.StrongTrans.id ((F.comp G).comp K)).naturality_comp f g
    have e : ((F.comp (G.comp K)).mapComp f g).hom = (((F.comp G).comp K).mapComp f g).hom := by
      change K.map₂ (G.map₂ (F.mapComp f g).hom) ≫ K.map₂ (G.mapComp _ _).hom ≫
          (K.mapComp _ _).hom =
        K.map₂ (G.map₂ (F.mapComp f g).hom ≫ (G.mapComp _ _).hom) ≫ (K.mapComp _ _).hom
      simp
    exact (congrArg (fun t => (idNat (K.map (G.map (F.map (f ≫ g))))).hom ≫ 𝟙 _ ◁ t) e).trans h

namespace MonoidalHomomorphismData

variable {M : Type u₀} [Bicategory.{w₀, v₀} M] {M' : Type u₁} [Bicategory.{w₁, v₁} M']
  {M'' : Type u₂} [Bicategory.{w₂, v₂} M''] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {T : TensorAssociator N} {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}
  {V : TensorUnit T} (F : MonoidalHomomorphismData U U') (G : MonoidalHomomorphismData U' U'')
  (K : MonoidalHomomorphismData U'' V)

/-- The comparison of the tensor constraints is natural. -/
theorem assocχ_squareComm {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    SquareComm (tensorComparisonNat (compFirst F G K).χ.hom f g)
      (tensorComparisonNat (compSecond F G K).χ.hom f g) (assocχ F G K A B).hom
      (assocχ F G K A' B').hom :=
  SquareComm.assoc_mapComp K.toPseudofunctor
    (tensorComparisonNat K.χ.hom (G.map (F.map f)) (G.map (F.map g)))
    (tensorComparisonNat G.χ.hom (F.map f) (F.map g))
    (G.mapSquare (tensorComparisonNat F.χ.hom f g)) (Pseudofunctor.mapSquare_comp _ _ _)

/-- The tensor constraint of the associator. -/
def assocTensorMod (A B : M) :
    T.tensorHom (𝟙 ((compFirst F G K).obj A)) (𝟙 ((compFirst F G K).obj B)) ≫
        (compSecond F G K).χApp A B ≅
      (compFirst F G K).χApp A B ≫ 𝟙 ((compFirst F G K).obj (S.tensorObj A B)) :=
  whiskerLeftIso _ (assocχ F G K A B).symm ≪≫ idTensorMod (compFirst F G K) A B

/-- The tensor constraint of the associator and that of an identity. -/
theorem assocTensorMod_squareComm (A B : M) :
    SquareComm (idTensorMod (compFirst F G K) A B) (assocTensorMod F G K A B) (𝟙 _)
      (assocχ F G K A B).hom :=
  SquareComm.whiskerLeftIso_trans _ _

/-- The transformation between the two bracketings of a composite. -/
def assocMTD : MonoidalTransformationData (compFirst F G K) (compSecond F G K) where
  toStrongTrans := assocStrongTrans F.toPseudofunctor G.toPseudofunctor K.toPseudofunctor
  tensorMod := assocTensorMod F G K
  tensorMod_naturality f g :=
    (SquareComm.whiskerLeft _ (SquareComm.inv _ _ (assocχ_squareComm F G K f g))).comp
      (law_id_tensorMod_naturality (compFirst F G K) f g)
  unitMod := ρ_ _ ≪≫ assocι F G K

/-- The associator satisfies (MBTA1). -/
theorem assocMTD_mbta1 : (assocMTD F G K).MBTA1 :=
  (MonoidalTransformationData.mbta1_iff_assocCube _).2 fun A B C =>
    SquareComm.congr_cube (eR := Iso.refl _) (eL := Iso.refl _) (eR' := assocRight F G K A B C)
      (eL' := assocLeft F G K A B C)
      ((MonoidalTransformationData.mbta1_iff_assocCube _).1 (idMTD_mbta1 (compFirst F G K)) A B C)
      (SquareComm.pasteNat_congr (T.tensorNat_congr (Iso.refl _) (assocχ F G K B C)
        (SquareComm.of_eq rfl) (assocTensorMod_squareComm F G K B C))
        (assocTensorMod_squareComm F G K A (S.tensorObj B C)))
      (SquareComm.pasteNat_congr (T.tensorNat_congr (assocχ F G K A B) (Iso.refl _)
        (assocTensorMod_squareComm F G K A B) (SquareComm.of_eq rfl))
        (assocTensorMod_squareComm F G K (S.tensorObj A B) C))
      (SquareComm.of_eq rfl) (assocωSquare F G K A B C)

/-- The unit constraint of the associator and that of an identity. -/
theorem assocι_squareComm :
    SquareComm ((idMTD (compFirst F G K)).unitMod ≪≫ (λ_ _).symm).symm
      ((assocMTD F G K).unitMod ≪≫ (λ_ _).symm).symm (𝟙 _) (assocι F G K).hom :=
  SquareComm.unit_trans _

/-- The associator satisfies (MBTA2). -/
theorem assocMTD_mbta2 : (assocMTD F G K).MBTA2 :=
  (MonoidalTransformationData.mbta2_iff_leftUnitCube _).2 fun A => by
    have h := (MonoidalTransformationData.mbta2_iff_leftUnitCube _).1
      (idMTD_mbta2 (compFirst F G K)) A
    simp only [unitSquareL, TensorAssociator.tensorNat_symm] at h ⊢
    exact SquareComm.congr_cube (eR := Iso.refl _) (eL := Iso.refl _) (eR' := Iso.refl _)
      (eL' := assocUnitLeft F G K A) h (SquareComm.of_eq rfl)
      (SquareComm.pasteNat_congr (T.tensorNat_congr (assocι F G K) (Iso.refl _)
        (assocι_squareComm F G K) (SquareComm.of_eq rfl))
        (assocTensorMod_squareComm F G K U.unit A))
      (SquareComm.of_eq rfl) (assocγSquare F G K A)

/-- The associator satisfies (MBTA3). -/
theorem assocMTD_mbta3 : (assocMTD F G K).MBTA3 :=
  (MonoidalTransformationData.mbta3_iff_rightUnitCube _).2 fun A => by
    have h := (MonoidalTransformationData.mbta3_iff_rightUnitCube _).1
      (idMTD_mbta3 (compFirst F G K)) A
    simp only [unitSquareR, TensorAssociator.tensorNat_symm] at h ⊢
    exact SquareComm.congr_cube (eR := Iso.refl _) (eL := Iso.refl _) (eR' := Iso.refl _)
      (eL' := assocUnitRight F G K A) h (SquareComm.of_eq rfl)
      (SquareComm.pasteNat_congr (T.tensorNat_congr (Iso.refl _) (assocι F G K)
        (SquareComm.of_eq rfl) (assocι_squareComm F G K))
        (assocTensorMod_squareComm F G K A U.unit))
      (SquareComm.of_eq rfl) (assocδEndSquare F G K A)

/-- The associator is a monoidal transformation. -/
theorem isMonoidalTransformation_assocMTD : (assocMTD F G K).IsMonoidalTransformation :=
  ⟨assocMTD_mbta1 F G K, assocMTD_mbta2 F G K, assocMTD_mbta3 F G K⟩

/-- Pasted squares on endomorphisms of the units correspond along the associator. -/
theorem unitsAlong_assocMTD {x : U.unit ⟶ U.unit} {x' : U'.unit ⟶ U'.unit}
    {x'' : U''.unit ⟶ U''.unit} {y : V.unit ⟶ V.unit} (s : x' ≫ F.ι.hom ≅ F.ι.hom ≫ F.map x)
    (t : x'' ≫ G.ι.hom ≅ G.ι.hom ≫ G.map x') (r : y ≫ K.ι.hom ≅ K.ι.hom ≫ K.map x'') :
    (assocMTD F G K).UnitsAlong (pasteNat r (K.mapSquare (pasteNat t (G.mapSquare s))))
      (pasteNat (pasteNat r (K.mapSquare t))
        ((SymBicatComp.compMonoidal G K).mapSquare s)) := by
  have hm : (SymBicatComp.compMonoidal G K).mapSquare s = K.mapSquare (G.mapSquare s) :=
    Pseudofunctor.mapSquare_comp _ _ _
  rw [hm]
  exact (SquareComm.rightUnitor_hom _).comp <|
    ((SquareComm.mapComp_hom K.toPseudofunctor t (G.mapSquare s)).whiskerLeft r).comp
      (SquareComm.associator_inv _ _ _)

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
