/-
The category of reductive groups and affine Hamiltonian schemes.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Composition
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Transport
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentUnit
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.HamiltonianVariety
import Canon.FurtherTheorems.MooreTachikawa.Category

/-!
# The category of reductive groups and affine Hamiltonian schemes

The objects are the reductive complex groups, and a morphism from `G` to `H` is an isomorphism class
of affine Hamiltonian schemes of finite type of `G × H`.  Morphisms compose by Hamiltonian reduction
of the zero fibre, and the identity is the cotangent bundle.  In the reduced version the schemes are
reduced and compose through the reduced zero fibre.

## Main definitions

* `HamiltonianCat reduced`: the objects.
* `HamiltonianCat.category`: the category.
* `HamiltonianCat.ofHom`, `HamiltonianCat.ofIso`: homomorphisms of groups as morphisms.

## Main results

* `HamiltonianCat.homMk_comp_eq`: composition is Hamiltonian reduction.
-/

noncomputable section

open CategoryTheory HopfAlgebra WithConv HamiltonianAlgebra FurtherTheorems.MooreTachikawa
open GarsideBaxter.MooreTachikawa (isomorphic_refl isomorphic_symm isomorphic_trans)

/-- A reductive complex group, as an object of the category of affine Hamiltonian schemes.  These
are reduced and compose through the reduced zero fibre if `reduced` holds. -/
structure HamiltonianCat (reduced : Prop) where
  /-- The group. -/
  group : ComplexAlgebraicGroup
  /-- The group is reductive. -/
  isReductive : IsReductive ℂ group.functions

namespace HamiltonianCat

variable {reduced : Prop}

/-- Isomorphism of the affine Hamiltonian schemes of finite type of two groups. -/
def setoid (reduced : Prop) (G H : ComplexAlgebraicGroup) :
    Setoid {X : Between G H // X.IsMorphism reduced} where
  r X Y := X.1.Isomorphic Y.1
  iseqv := ⟨fun _ ↦ isomorphic_refl _, isomorphic_symm, isomorphic_trans⟩

/-- The cotangent bundle of a group. -/
def cotangent (G : ComplexAlgebraicGroup) : Between G G :=
  (FurtherTheorems.MooreTachikawa.cotangent G).toAlgebra

theorem isCotangent_cotangent (G : ComplexAlgebraicGroup) : (cotangent G).IsCotangent := by
  obtain ⟨e, he⟩ := FurtherTheorems.MooreTachikawa.isCotangent_cotangent G
  exact ⟨e, he.bracket_base, he.bracket_fibre_base, he.bracket_fibre, he.source_base,
    he.source_fibre, he.target_base, he.target_fibre, he.source_comoment, he.target_comoment⟩

variable {G H K : HamiltonianCat reduced}

/-- A composite of two affine Hamiltonian schemes. -/
def comp (X : {X : Between G.group H.group // X.IsMorphism reduced})
    (Y : {Y : Between H.group K.group // Y.IsMorphism reduced}) :
    {Z : Between G.group K.group // Z.IsMorphism reduced} :=
  let h := exists_isCompositeThrough G.isReductive H.isReductive K.isReductive X.2 Y.2
  ⟨h.choose, h.choose_spec.isMorphism H.isReductive X.2 Y.2⟩

theorem isCompositeThrough_comp (X : {X : Between G.group H.group // X.IsMorphism reduced})
    (Y : {Y : Between H.group K.group // Y.IsMorphism reduced}) :
    IsCompositeThrough reduced X.1 Y.1 (comp X Y).1 :=
  (exists_isCompositeThrough G.isReductive H.isReductive K.isReductive X.2 Y.2).choose_spec

/-- The category of reductive groups and affine Hamiltonian schemes. -/
instance category : Category (HamiltonianCat reduced) where
  Hom G H := Quotient (setoid reduced G.group H.group)
  id G := Quotient.mk _ ⟨cotangent G.group, (isCotangent_cotangent _).isMorphism⟩
  comp := fun {_ _ _} ↦ Quotient.map₂ comp fun _ _ hX _ _ hY ↦
    (isCompositeThrough_comp _ _).isomorphic hX hY (isCompositeThrough_comp _ _)
  id_comp := fun {G _} f ↦ Quotient.inductionOn f fun X ↦ Quotient.sound <|
    haveI := G.isReductive.1
    (isCompositeThrough_comp _ _).isomorphic (isomorphic_refl _) (isomorphic_refl _)
      ((isCotangent_cotangent G.group).isCompositeThrough_left X.2)
  comp_id := fun {_ H} f ↦ Quotient.inductionOn f fun X ↦ Quotient.sound <|
    haveI := H.isReductive.1
    (isCompositeThrough_comp _ _).isomorphic (isomorphic_refl _) (isomorphic_refl _)
      ((isCotangent_cotangent H.group).isCompositeThrough_right X.2)
  assoc := fun {_ H K _} f g h ↦ Quotient.inductionOn₃ f g h fun X Y Z ↦ Quotient.sound <|
    (isCompositeThrough_comp X Y).assoc H.isReductive K.isReductive (isCompositeThrough_comp _ _)
      (isCompositeThrough_comp Y Z) (isCompositeThrough_comp _ _)

/-- The morphism given by an affine Hamiltonian scheme. -/
def homMk (X : Between G.group H.group) (hX : X.IsMorphism reduced) : G ⟶ H :=
  Quotient.mk _ ⟨X, hX⟩

theorem exists_homMk (f : G ⟶ H) : ∃ X hX, f = homMk X hX :=
  Quotient.inductionOn f fun X ↦ ⟨X.1, X.2, rfl⟩

theorem homMk_eq {X Y : Between G.group H.group} {hX : X.IsMorphism reduced}
    {hY : Y.IsMorphism reduced} : homMk X hX = homMk Y hY ↔ X.Isomorphic Y :=
  Quotient.eq

/-- Morphisms compose by Hamiltonian reduction. -/
theorem homMk_comp_eq {X : Between G.group H.group} {Y : Between H.group K.group}
    {Z : Between G.group K.group} {hX : X.IsMorphism reduced} {hY : Y.IsMorphism reduced}
    {hZ : Z.IsMorphism reduced} :
    homMk X hX ≫ homMk Y hY = homMk Z hZ ↔ IsCompositeThrough reduced X Y Z :=
  homMk_eq.trans ⟨fun h ↦ (isCompositeThrough_comp ⟨X, hX⟩ ⟨Y, hY⟩).of_isomorphic H.isReductive h,
    fun h ↦ (isCompositeThrough_comp ⟨X, hX⟩ ⟨Y, hY⟩).isomorphic (isomorphic_refl _)
      (isomorphic_refl _) h⟩

/-- The identities are the cotangent bundles. -/
theorem homMk_eq_id {T : Between G.group G.group} {hT : T.IsMorphism reduced} :
    homMk T hT = 𝟙 G ↔ T.IsCotangent :=
  have := G.isReductive.1
  ⟨fun h ↦ (isCotangent_cotangent _).of_isomorphic (isomorphic_symm (homMk_eq.1 h)), fun h ↦
    (Category.comp_id _).symm.trans
      (homMk_comp_eq.2 (h.isCompositeThrough_left (isCotangent_cotangent _).isMorphism))⟩

/-- A homomorphism `H → G` of groups, given on functions by `φ`, as a morphism from `G` to `H`: the
cotangent bundle of `G` with the second copy of `G` read through it. -/
def ofHom (φ : G.group.functions →ₐc[ℂ] H.group.functions) : G ⟶ H :=
  homMk ((cotangent G.group).pullTarget φ) (isCotangent_cotangent _).isMorphism.pullTarget

theorem homMk_ofHom (X : Between G.group H.group) (hX : X.IsMorphism reduced)
    (φ : H.group.functions →ₐc[ℂ] K.group.functions) :
    homMk X hX ≫ ofHom φ = homMk (X.pullTarget φ) hX.pullTarget :=
  have := H.isReductive.1
  homMk_comp_eq.2 (((isCotangent_cotangent _).isCompositeThrough_right hX).pullTarget
    H.isReductive φ)

theorem ofHom_comp (φ : G.group.functions →ₐc[ℂ] H.group.functions)
    (ψ : H.group.functions →ₐc[ℂ] K.group.functions) : ofHom φ ≫ ofHom ψ = ofHom (ψ.comp φ) :=
  (homMk_ofHom _ _ _).trans (homMk_eq.2 (isomorphic_pullTarget_comp _ _ _))

theorem ofHom_id (G : HamiltonianCat reduced) : ofHom (BialgHom.id ℂ G.group.functions) = 𝟙 G :=
  homMk_eq.2 (isomorphic_pullTarget_id _)

/-- An isomorphism of groups followed by an affine Hamiltonian scheme. -/
theorem ofHom_homMk (e : G.group.functions ≃ₐc[ℂ] H.group.functions) (X : Between H.group K.group)
    (hX : X.IsMorphism reduced) : ofHom e.toBialgHom ≫ homMk X hX =
      homMk (X.pullSource e.symm.toBialgHom) hX.pullSource :=
  have := G.isReductive.1
  homMk_comp_eq.2 (((isCotangent_cotangent _).isCompositeThrough_left hX.pullSource).of_pullSource
    G.isReductive H.isReductive e)

/-- An isomorphism of groups as an isomorphism of the category. -/
def ofIso (e : G.group.functions ≃ₐc[ℂ] H.group.functions) : G ≅ H where
  hom := ofHom e.toBialgHom
  inv := ofHom e.symm.toBialgHom
  hom_inv_id := by
    rw [ofHom_comp, ← ofHom_id]
    exact congrArg ofHom (BialgHom.ext e.symm_apply_apply)
  inv_hom_id := by
    rw [ofHom_comp, ← ofHom_id]
    exact congrArg ofHom (BialgHom.ext e.apply_symm_apply)

end HamiltonianCat
