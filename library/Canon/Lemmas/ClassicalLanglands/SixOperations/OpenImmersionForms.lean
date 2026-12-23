import Canon.ClassicalLanglands.DModule.FormOperators
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Operators
import Canon.Lemmas.ClassicalLanglands.TopForm.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Vector fields and top forms along an open immersion

An open immersion `f : X ⟶ Y` identifies the parts of a given dimension, the vector fields on an
open with those on its image, compatibly with brackets, and hence gives the pullback of top
forms, which commutes with restriction and takes Lie derivatives to Lie derivatives.

## Main definitions

* `ClassicalLanglands.openVectorField`: a vector field moved to the image.
* `ClassicalLanglands.openFormPull`: the pullback of top forms.

## Main results

* `ClassicalLanglands.openFormPull_bijective`: on an open and its image it is bijective.
* `ClassicalLanglands.openFormPull_lieDerivative`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [IsOpenImmersion f.left]

/-- The image of an open lies in the opens whose preimage contains it. -/
lemma image_le_of_le_preimage {W : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V) :
    f.left ''ᵁ W ≤ V :=
  (f.left.image_mono h).trans (f.left.image_preimage_le V)

lemma le_preimage_image (W : X.left.Opens) : W ≤ f.left ⁻¹ᵁ f.left ''ᵁ W :=
  (f.left.preimage_image_eq W).ge

lemma preimage_le_of_le_image {W : X.left.Opens} {V : Y.left.Opens} (h : V ≤ f.left ''ᵁ W) :
    f.left ⁻¹ᵁ V ≤ W :=
  (f.left.preimage_mono h).trans (f.left.preimage_image_eq W).le

lemma le_image_preimage {W : X.left.Opens} {V : Y.left.Opens} (h : V ≤ f.left ''ᵁ W) :
    V ≤ f.left ''ᵁ f.left ⁻¹ᵁ V := fun y hy => by
  obtain ⟨x, _, rfl⟩ := h hy
  exact ⟨x, hy, rfl⟩

/-- Functions on an open of the source as functions on its image. -/
def imageFunctions (W : X.left.Opens) : Γ(X.left, W) ≃ₐ[k] Γ(Y.left, f.left ''ᵁ W) :=
  (sectionsAlgEquiv f (f.left.image_le_opensRange W) (eq_preimage_image f W)).symm

lemma imageFunctions_symm_apply (W : X.left.Opens) (a : Γ(Y.left, f.left ''ᵁ W)) :
    (imageFunctions f W).symm a = pullbackSections f (le_preimage_image f W) a :=
  rfl

lemma pullbackSections_imageFunctions (W : X.left.Opens) (a : Γ(X.left, W)) :
    pullbackSections f (le_preimage_image f W) (imageFunctions f W a) = a :=
  (imageFunctions f W).symm_apply_apply a

lemma imageFunctions_restrict {W W' : X.left.Opens} (h : W' ≤ W) (a : Γ(X.left, W)) :
    restrictSections Y (Scheme.Hom.image_mono f.left h) (imageFunctions f W a) =
      imageFunctions f W' (restrictSections X h a) :=
  restrict_sectionsAlgEquiv_symm f (f.left.image_le_opensRange W) (eq_preimage_image f W)
    (f.left.image_le_opensRange W') (eq_preimage_image f W') _ h a

omit [IsOpenImmersion f.left] in
/-- Pullback of functions commutes with restriction. -/
lemma restrictSections_pullbackSections {W W' : X.left.Opens} {V V' : Y.left.Opens}
    (hW : W ≤ f.left ⁻¹ᵁ V) (hW' : W' ≤ f.left ⁻¹ᵁ V') (h : W' ≤ W) (hV : V' ≤ V)
    (m : Γ(Y.left, V)) :
    restrictSections X h (pullbackSections f hW m) =
      pullbackSections f hW' (restrictSections Y hV m) :=
  (restrict_pullbackSections f hW h m).trans (pullbackSections_restrict f hW' hV m)

/-- Pulling back a function and pushing it to the image restricts it. -/
lemma imageFunctions_pullbackSections {W : X.left.Opens} {V : Y.left.Opens}
    (hW : W ≤ f.left ⁻¹ᵁ V) (m : Γ(Y.left, V)) :
    imageFunctions f W (pullbackSections f hW m) =
      restrictSections Y (image_le_of_le_preimage f hW) m := by
  refine Eq.trans (congrArg (imageFunctions f W) ?_) ((imageFunctions f W).apply_symm_apply _)
  exact pullbackSections_restrict f (le_preimage_image f W) (image_le_of_le_preimage f hW) m

/-- Functions on an open inside the image as functions on its preimage. -/
abbrev preimageFunctions {W : X.left.Opens} {V : Y.left.Opens} (hV : V ≤ f.left ''ᵁ W) :
    Γ(Y.left, V) ≃ₐ[k] Γ(X.left, f.left ⁻¹ᵁ V) :=
  sectionsAlgEquiv f (hV.trans (f.left.image_le_opensRange W)) rfl

/-- An operator on an open, moved to its image. -/
abbrev imageOperators (W : X.left.Opens) :
    differentialOperatorsOn X W ≃ₐ[k] differentialOperatorsOn Y (f.left ''ᵁ W) :=
  (openOperatorsEquiv f W).symm

/-- The operator on the image is the one on `W` through the pullback of functions. -/
lemma imageOperators_apply {W W' : X.left.Opens} {V : Y.left.Opens} (hV : V ≤ f.left ''ᵁ W)
    (hW : W' ≤ W) (h : W' ≤ f.left ⁻¹ᵁ V) (P : differentialOperatorsOn X W)
    (m : Γ(Y.left, V)) :
    pullbackSections f h ((imageOperators f W P).1 ⟨V, hV⟩ m) =
      P.1 ⟨W', hW⟩ (pullbackSections f h m) := by
  have e := P.2.1 ⟨f.left ⁻¹ᵁ V, preimage_le_of_le_image f hV⟩ ⟨W', hW⟩ h
    (preimageFunctions f hV m)
  refine Eq.trans ?_ (e.trans (congrArg (P.1 ⟨W', hW⟩) (restrict_pullbackSections f le_rfl h m)))
  refine (restrict_pullbackSections f le_rfl h _).symm.trans (congrArg (restrictSections X h) ?_)
  exact pushOperators_apply f (f.left.image_le_opensRange W) (f.left.preimage_image_eq W).le P
    ⟨V, hV⟩ m

/-- Moving operators to the image commutes with restriction. -/
lemma imageOperators_restrictOperators {W W' : X.left.Opens} (h : W' ≤ W)
    (P : differentialOperatorsOn X W) :
    restrictOperators Y (Scheme.Hom.image_mono f.left h) (imageOperators f W P) =
      imageOperators f W' (restrictOperators X h P) :=
  Subtype.ext (funext fun _ => rfl)

/-- The image of the part of dimension `n` lies in the part of dimension `n`. -/
lemma image_le_dimensionLocus {W : X.left.Opens} {n : ℕ} (h : W ≤ dimensionLocus X n) :
    f.left ''ᵁ W ≤ dimensionLocus Y n := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.1 (h hx)
  refine Opens.mem_sSup.2 ⟨f.left ''ᵁ U, ?_, x, hxU, rfl⟩
  change SmoothOfRelativeDimension n _
  rw [← Scheme.Hom.isoImage_inv_ι f.left U, Category.assoc, Category.assoc, Over.w f]
  have : SmoothOfRelativeDimension n (Scheme.Opens.ι U ≫ X.hom) := hU
  have h0 : SmoothOfRelativeDimension (0 + n)
      ((f.left.isoImage U).inv ≫ Scheme.Opens.ι U ≫ X.hom) := inferInstance
  rwa [zero_add] at h0

/-- The preimage of the part of dimension `n` lies in the part of dimension `n`. -/
lemma preimage_le_dimensionLocus {V : Y.left.Opens} {n : ℕ} (h : V ≤ dimensionLocus Y n) :
    f.left ⁻¹ᵁ V ≤ dimensionLocus X n := by
  intro x hx
  obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.1 (h hx)
  refine Opens.mem_sSup.2 ⟨f.left ⁻¹ᵁ U, ?_, hxU⟩
  change SmoothOfRelativeDimension n _
  rw [← Over.w f, ← morphismRestrict_ι_assoc]
  have : SmoothOfRelativeDimension n (Scheme.Opens.ι U ≫ Y.hom) := hU
  have h0 : SmoothOfRelativeDimension (0 + n)
      ((f.left ∣_ U) ≫ Scheme.Opens.ι U ≫ Y.hom) := inferInstance
  rwa [zero_add] at h0

/-- Conjugation by an isomorphism of algebras keeps the Leibniz rule. -/
lemma leibniz_algEquiv_conj {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (e : A ≃ₐ[k] B) {P : Module.End k A} (h : ∀ a b, P (a * b) = a * P b + b * P a) (a b : B) :
    e.toLinearEquiv.conj P (a * b) =
      a * e.toLinearEquiv.conj P b + b * e.toLinearEquiv.conj P a := by
  change e (P (e.symm (a * b))) = a * e (P (e.symm b)) + b * e (P (e.symm a))
  rw [map_mul, h, map_add, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]

/-- A vector field on an open, moved to its image. -/
def openVectorField (W : X.left.Opens) :
    vectorFields X W ≃+ vectorFields Y (f.left ''ᵁ W) where
  toFun θ := ⟨imageOperators f W θ.1,
    fun V => leibniz_algEquiv_conj (preimageFunctions f V.2).symm
      (θ.2 ⟨f.left ⁻¹ᵁ V.1, preimage_le_of_le_image f V.2⟩)⟩
  invFun θ := ⟨(imageOperators f W).symm θ.1,
    fun V => leibniz_algEquiv_conj (imageFunctions f V.1).symm
      (θ.2 ⟨f.left ''ᵁ V.1, Scheme.Hom.image_mono f.left V.2⟩)⟩
  left_inv θ := Subtype.ext ((imageOperators f W).symm_apply_apply θ.1)
  right_inv θ := Subtype.ext ((imageOperators f W).apply_symm_apply θ.1)
  map_add' θ η := Subtype.ext (map_add (imageOperators f W) θ.1 η.1)

lemma coe_openVectorField {W : X.left.Opens} (θ : vectorFields X W) :
    (openVectorField f W θ).1 = imageOperators f W θ.1 :=
  rfl

lemma openVectorField_restrict {W W' : X.left.Opens} (h : W' ≤ W) (θ : vectorFields X W) :
    restrictVectorField (Scheme.Hom.image_mono f.left h) (openVectorField f W θ) =
      openVectorField f W' (restrictVectorField h θ) :=
  Subtype.ext (imageOperators_restrictOperators f h θ.1)

/-- Multiplication by a function moved to the image. -/
lemma imageOperators_mulOn {W : X.left.Opens} (a : Γ(X.left, W)) :
    imageOperators f W (mulOn X W a) =
      mulOn Y (f.left ''ᵁ W) (imageFunctions f W a) := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun m => (preimageFunctions f V.2).injective ?_)
  refine (imageOperators_apply f V.2 (preimage_le_of_le_image f V.2) le_rfl
    (mulOn X W a) m).trans ?_
  change restrictSections X _ a * _ = pullbackSections f (le_refl (f.left ⁻¹ᵁ V.1))
    (restrictSections Y V.2 (imageFunctions f W a) * m)
  rw [map_mul]
  refine congrArg (· * _) ?_
  have e := restrictSections_pullbackSections f (le_preimage_image f W) le_rfl
    (preimage_le_of_le_image f V.2) V.2 (imageFunctions f W a)
  rwa [pullbackSections_imageFunctions] at e

lemma openVectorField_smul {W : X.left.Opens} (a : Γ(X.left, W)) (θ : vectorFields X W) :
    openVectorField f W (a • θ) = imageFunctions f W a • openVectorField f W θ :=
  Subtype.ext ((map_mul (imageOperators f W) _ _).trans
    (congrArg (· * _) (imageOperators_mulOn f a)))

lemma openVectorField_bracket {W : X.left.Opens} (θ η : vectorFields X W) :
    openVectorField f W (vectorFieldBracket θ η) =
      vectorFieldBracket (openVectorField f W θ) (openVectorField f W η) :=
  Subtype.ext ((map_sub (imageOperators f W) _ _).trans
    (congrArg₂ (· - ·) (map_mul _ _ _) (map_mul _ _ _)))

lemma imageFunctions_vectorFieldApply {W : X.left.Opens} (θ : vectorFields X W)
    (a : Γ(X.left, W)) :
    imageFunctions f W (vectorFieldApply θ a) =
      vectorFieldApply (openVectorField f W θ) (imageFunctions f W a) := by
  apply (imageFunctions f W).symm.injective
  rw [AlgEquiv.symm_apply_apply, imageFunctions_symm_apply]
  refine ((imageOperators_apply f le_rfl le_rfl (le_preimage_image f W) θ.1
    (imageFunctions f W a)).trans ?_).symm
  rw [pullbackSections_imageFunctions]
  rfl

/-- An alternating form read through a semilinear map and the inverse of an isomorphism. -/
def transportAlternating {A A' M M' : Type*} [CommRing A] [CommRing A'] [AddCommGroup M]
    [Module A M] [AddCommGroup M'] [Module A' M'] {n : ℕ} (e : A ≃+* A') (g : M →+ M')
    (hg : ∀ (a : A) m, g (a • m) = e a • g m) (ω : M' [⋀^Fin n]→ₗ[A'] A') :
    M [⋀^Fin n]→ₗ[A] A where
  toFun v := e.symm (ω (g ∘ v))
  map_update_add' v i x y := by
    rw [Function.comp_update, Function.comp_update, Function.comp_update, map_add,
      AlternatingMap.map_update_add, map_add]
  map_update_smul' v i a x := by
    rw [Function.comp_update, Function.comp_update, hg, AlternatingMap.map_update_smul,
      smul_eq_mul, map_mul, e.symm_apply_apply, smul_eq_mul]
  map_eq_zero_of_eq' v i j h hij := by
    rw [ω.map_eq_zero_of_eq (g ∘ v) (congrArg g h) hij, map_zero]

/-- An alternating form on the image of an open, read on the open. -/
def imageAlternating (W : X.left.Opens) {n : ℕ}
    (ω : vectorFields Y (f.left ''ᵁ W) [⋀^Fin n]→ₗ[Γ(Y.left, f.left ''ᵁ W)]
      Γ(Y.left, f.left ''ᵁ W)) :
    vectorFields X W [⋀^Fin n]→ₗ[Γ(X.left, W)] Γ(X.left, W) :=
  transportAlternating (imageFunctions f W).toRingEquiv (openVectorField f W).toAddMonoidHom
    (fun a θ => openVectorField_smul f a θ) ω

section

variable {Z : Over (Spec (CommRingCat.of k))} {U : Z.left.Opens} (η : TopForm Z U) {n : ℕ}

/-- The alternating forms of degree `n` on the vector fields on an open. -/
private def AlternatingForm (Z : Over (Spec (CommRingCat.of k))) (n : ℕ) (V : Z.left.Opens) :
    Type u :=
  vectorFields Z V [⋀^Fin n]→ₗ[Γ(Z.left, V)] Γ(Z.left, V)

/-- The value of a form on an open of dimension `n`, given as a pair. -/
private def evalAt (W : {W : Z.left.Opens // W ≤ U ⊓ dimensionLocus Z n}) :
    AlternatingForm Z n W.1 :=
  η.eval n W

/-- The value of a form on an open of dimension `n`. -/
private def evalOn {V : Z.left.Opens} (hV : V ≤ U ⊓ dimensionLocus Z n) :
    vectorFields Z V [⋀^Fin n]→ₗ[Γ(Z.left, V)] Γ(Z.left, V) :=
  let x : AlternatingForm Z n V := evalAt η ⟨V, hV⟩
  x

/-- The value of a form on vector fields on an open of dimension `n`. -/
private def valueOn {V : Z.left.Opens} (hV : V ≤ U ⊓ dimensionLocus Z n)
    (v : Fin n → vectorFields Z V) : Γ(Z.left, V) :=
  evalOn η hV v

private lemma restrict_valueOn {V V' : Z.left.Opens} (hV : V ≤ U ⊓ dimensionLocus Z n)
    (hV' : V' ≤ U ⊓ dimensionLocus Z n) (h : V' ≤ V) (v : Fin n → vectorFields Z V) :
    restrictSections Z h (valueOn η hV v) = valueOn η hV' fun j => restrictVectorField h (v j) :=
  η.restrict_eval (W := ⟨V, hV⟩) (W' := ⟨V', hV'⟩) h v

private lemma valueOn_restrict {U' V : Z.left.Opens} (h : U' ≤ U)
    (hV' : V ≤ U' ⊓ dimensionLocus Z n) (hV : V ≤ U ⊓ dimensionLocus Z n)
    (v : Fin n → vectorFields Z V) :
    valueOn (TopForm.restrict h η) hV' v = valueOn η hV v :=
  rfl

private lemma valueOn_smul {V : Z.left.Opens} (a : Γ(Z.left, U)) (hV : V ≤ U ⊓ dimensionLocus Z n)
    (v : Fin n → vectorFields Z V) :
    valueOn (a • η) hV v = restrictSections Z (hV.trans inf_le_left) a * valueOn η hV v :=
  rfl

private lemma valueOn_lieDerivative {V : Z.left.Opens} (θ : vectorFields Z U)
    (hV : V ≤ U ⊓ dimensionLocus Z n) (v : Fin n → vectorFields Z V) :
    valueOn (TopForm.lieDerivative θ η) hV v =
      lieForm (restrictVectorField (hV.trans inf_le_left) θ) (evalOn η hV) v :=
  rfl

private lemma ext_valueOn {η θ : TopForm Z U}
    (h : ∀ n (V : Z.left.Opens) (hV : V ≤ U ⊓ dimensionLocus Z n) v,
      valueOn η hV v = valueOn θ hV v) : η = θ :=
  TopForm.ext fun n W v => h n W.1 W.2 v

end

/-- The value of a pulled back form on an open of dimension `n`. -/
private abbrev pullAlternating {W : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
    (η : TopForm Y V) (i : FormIndex X W) :
    vectorFields X i.2.1 [⋀^Fin i.1]→ₗ[Γ(X.left, i.2.1)] Γ(X.left, i.2.1) :=
  imageAlternating f i.2.1 (evalOn η (le_inf
    (image_le_of_le_preimage f ((i.2.2.trans inf_le_left).trans h))
    (image_le_dimensionLocus f (i.2.2.trans inf_le_right))))

private lemma imageFunctions_pullAlternating {W : X.left.Opens} {V : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ V) (η : TopForm Y V) (i : FormIndex X W)
    (hV : f.left ''ᵁ i.2.1 ≤ V ⊓ dimensionLocus Y i.1) (v : Fin i.1 → vectorFields X i.2.1) :
    imageFunctions f i.2.1 (pullAlternating f h η i v) =
      valueOn η hV fun j => openVectorField f i.2.1 (v j) :=
  (imageFunctions f i.2.1).apply_symm_apply _

private lemma pullAlternating_mem {W : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
    (η : TopForm Y V) : pullAlternating f h η ∈ topForms X W := fun n W₁ W₂ hle v => by
  have hV : ∀ W' : {W' : X.left.Opens // W' ≤ W ⊓ dimensionLocus X n},
      f.left ''ᵁ W'.1 ≤ V ⊓ dimensionLocus Y n := fun W' =>
    le_inf (image_le_of_le_preimage f ((W'.2.trans inf_le_left).trans h))
      (image_le_dimensionLocus f (W'.2.trans inf_le_right))
  refine (imageFunctions f W₂.1).injective ((imageFunctions_restrict f hle _).symm.trans ?_)
  refine (congrArg (restrictSections Y _)
    (imageFunctions_pullAlternating f h η ⟨n, W₁⟩ (hV W₁) v)).trans ?_
  refine Eq.trans ?_ (imageFunctions_pullAlternating f h η ⟨n, W₂⟩ (hV W₂) _).symm
  refine (restrict_valueOn η (hV W₁) (hV W₂) (Scheme.Hom.image_mono f.left hle) _).trans ?_
  exact congrArg (valueOn η (hV W₂)) (funext fun j => openVectorField_restrict f hle (v j))

/-- The pullback of a top form along an open immersion. -/
def pulledForm {W : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V) (η : TopForm Y V) :
    TopForm X W :=
  ⟨pullAlternating f h η, pullAlternating_mem f h η⟩

private lemma imageFunctions_valueOn_pulledForm {W : X.left.Opens} {V : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ V) (η : TopForm Y V) {n : ℕ} {W' : X.left.Opens}
    (hW : W' ≤ W ⊓ dimensionLocus X n) (hV : f.left ''ᵁ W' ≤ V ⊓ dimensionLocus Y n)
    (v : Fin n → vectorFields X W') :
    imageFunctions f W' (valueOn (pulledForm f h η) hW v) =
      valueOn η hV fun j => openVectorField f W' (v j) :=
  imageFunctions_pullAlternating f h η ⟨n, W', hW⟩ hV v

/-- **The pullback of top forms along an open immersion.** -/
def openFormPull {W : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V) :
    TopForm Y V →+ TopForm X W :=
  AddMonoidHom.mk' (pulledForm f h)
    fun _ _ => ext_valueOn fun _ W' _ _ => map_add (imageFunctions f W').symm _ _

lemma openFormPull_restrict {W W' : X.left.Opens} {V V' : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
    (h' : W' ≤ f.left ⁻¹ᵁ V') (hW : W' ≤ W) (hV : V' ≤ V) (η : TopForm Y V) :
    TopForm.restrict hW (openFormPull f h η) = openFormPull f h' (TopForm.restrict hV η) := by
  refine ext_valueOn fun n W₁ hW₁ v => (imageFunctions f W₁).injective ?_
  have h₁ : f.left ''ᵁ W₁ ≤ V' ⊓ dimensionLocus Y n :=
    le_inf (image_le_of_le_preimage f ((hW₁.trans inf_le_left).trans h'))
      (image_le_dimensionLocus f (hW₁.trans inf_le_right))
  have h₂ : f.left ''ᵁ W₁ ≤ V ⊓ dimensionLocus Y n := h₁.trans (inf_le_inf_right _ hV)
  refine (congrArg (imageFunctions f W₁) (valueOn_restrict (pulledForm f h η) hW hW₁
    (hW₁.trans (inf_le_inf_right _ hW)) v)).trans ?_
  refine (imageFunctions_valueOn_pulledForm f h η _ h₂ v).trans ?_
  exact (valueOn_restrict η hV h₁ h₂ _).symm.trans
    (imageFunctions_valueOn_pulledForm f h' (TopForm.restrict hV η) hW₁ h₁ v).symm

lemma openFormPull_restrict_target {W : X.left.Opens} {V V' : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
    (h' : W ≤ f.left ⁻¹ᵁ V') (hV : V' ≤ V) (η : TopForm Y V) :
    openFormPull f h' (TopForm.restrict hV η) = openFormPull f h η :=
  rfl

lemma openFormPull_smul {W : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
    (a : Γ(Y.left, V)) (η : TopForm Y V) :
    openFormPull f h (a • η) = pullbackSections f h a • openFormPull f h η := by
  refine ext_valueOn fun n W' hW v => (imageFunctions f W').injective ?_
  have hV : f.left ''ᵁ W' ≤ V ⊓ dimensionLocus Y n :=
    le_inf (image_le_of_le_preimage f ((hW.trans inf_le_left).trans h))
      (image_le_dimensionLocus f (hW.trans inf_le_right))
  refine (imageFunctions_valueOn_pulledForm f h (a • η) hW hV v).trans ?_
  refine (valueOn_smul η a hV _).trans (Eq.trans ?_ (congrArg (imageFunctions f W')
    (valueOn_smul (pulledForm f h η) (pullbackSections f h a) hW v)).symm)
  refine Eq.trans ?_ (map_mul (imageFunctions f W') _ _).symm
  refine congrArg₂ (· * ·) ?_ (imageFunctions_valueOn_pulledForm f h η hW hV v).symm
  rw [restrictSections_pullbackSections f h ((hW.trans inf_le_left).trans h) _ le_rfl,
    restrictSections_self, imageFunctions_pullbackSections]

/-- A vector field on an open inside the image, moved to the preimage. -/
def preimageVectorField (V : Y.left.Opens) :
    vectorFields Y V →+ vectorFields X (f.left ⁻¹ᵁ V) :=
  (openVectorField f (f.left ⁻¹ᵁ V)).symm.toAddMonoidHom.comp
    (AddMonoidHom.mk' (restrictVectorField (image_le_of_le_preimage f le_rfl))
      fun _ _ => Subtype.ext (map_add (restrictOperators Y _) _ _))

private lemma openVectorField_preimageVectorField (V : Y.left.Opens) (θ : vectorFields Y V) :
    openVectorField f (f.left ⁻¹ᵁ V) (preimageVectorField f V θ) =
      restrictVectorField (image_le_of_le_preimage f le_rfl) θ :=
  (openVectorField f (f.left ⁻¹ᵁ V)).apply_symm_apply _

private lemma preimageVectorField_smul (V : Y.left.Opens) (a : Γ(Y.left, V))
    (θ : vectorFields Y V) :
    preimageVectorField f V (a • θ) =
      pullbackSections f (le_refl (f.left ⁻¹ᵁ V)) a • preimageVectorField f V θ := by
  apply (openVectorField f (f.left ⁻¹ᵁ V)).injective
  refine (openVectorField_preimageVectorField f V (a • θ)).trans
    (Eq.trans ?_ (openVectorField_smul f _ _).symm)
  exact (restrictVectorField_smul _ a θ).trans (congrArg₂ (· • ·)
    (imageFunctions_pullbackSections f le_rfl a).symm
    (openVectorField_preimageVectorField f V θ).symm)

private lemma preimageVectorField_restrict {V V' : Y.left.Opens} (h : V' ≤ V)
    (θ : vectorFields Y V) :
    restrictVectorField (fun _ hx => h hx : f.left ⁻¹ᵁ V' ≤ f.left ⁻¹ᵁ V)
        (preimageVectorField f V θ) =
      preimageVectorField f V' (restrictVectorField h θ) := by
  apply (openVectorField f (f.left ⁻¹ᵁ V')).injective
  refine (openVectorField_restrict f _ _).symm.trans ?_
  refine (congrArg (restrictVectorField _) (openVectorField_preimageVectorField f V θ)).trans ?_
  refine Eq.trans ?_ (openVectorField_preimageVectorField f V' _).symm
  exact (restrictVectorField_trans _ _ θ).trans (restrictVectorField_trans _ _ θ).symm

/-- The value on an open of dimension `n` of the form on the image with a given pullback. -/
def pushAlternating {W : X.left.Opens} (ζ : TopForm X W)
    (i : FormIndex Y (f.left ''ᵁ W)) :
    vectorFields Y i.2.1 [⋀^Fin i.1]→ₗ[Γ(Y.left, i.2.1)] Γ(Y.left, i.2.1) :=
  transportAlternating (preimageFunctions f (i.2.2.trans inf_le_left)).toRingEquiv
    (preimageVectorField f i.2.1) (preimageVectorField_smul f i.2.1)
    (evalOn ζ (le_inf (preimage_le_of_le_image f (i.2.2.trans inf_le_left))
      (preimage_le_dimensionLocus f (i.2.2.trans inf_le_right))))

private lemma preimageFunctions_pushAlternating {W : X.left.Opens} (ζ : TopForm X W)
    (i : FormIndex Y (f.left ''ᵁ W)) (hW : f.left ⁻¹ᵁ i.2.1 ≤ W ⊓ dimensionLocus X i.1)
    (v : Fin i.1 → vectorFields Y i.2.1) :
    preimageFunctions f (i.2.2.trans inf_le_left) (pushAlternating f ζ i v) =
      valueOn ζ hW fun j => preimageVectorField f i.2.1 (v j) :=
  (preimageFunctions f (i.2.2.trans inf_le_left)).apply_symm_apply _

private lemma preimage_le_inf {W : X.left.Opens} {n : ℕ} {V : Y.left.Opens}
    (hV : V ≤ f.left ''ᵁ W ⊓ dimensionLocus Y n) : f.left ⁻¹ᵁ V ≤ W ⊓ dimensionLocus X n :=
  le_inf (preimage_le_of_le_image f (hV.trans inf_le_left))
    (preimage_le_dimensionLocus f (hV.trans inf_le_right))

private lemma pushAlternating_mem {W : X.left.Opens} (ζ : TopForm X W) :
    pushAlternating f ζ ∈ topForms Y (f.left ''ᵁ W) := fun n V V' h v => by
  have hle : f.left ⁻¹ᵁ V'.1 ≤ f.left ⁻¹ᵁ V.1 := fun _ hx => h hx
  refine (preimageFunctions f (V'.2.trans inf_le_left)).injective ?_
  refine (restrict_sectionsAlgEquiv f ((V.2.trans inf_le_left).trans (f.left.image_le_opensRange W))
    rfl ((V'.2.trans inf_le_left).trans (f.left.image_le_opensRange W)) rfl h hle _).symm.trans ?_
  refine (congrArg (restrictSections X hle)
    (preimageFunctions_pushAlternating f ζ ⟨n, V⟩ (preimage_le_inf f V.2) v)).trans ?_
  refine Eq.trans ?_ (preimageFunctions_pushAlternating f ζ ⟨n, V'⟩ (preimage_le_inf f V'.2) _).symm
  refine (restrict_valueOn ζ _ (preimage_le_inf f V'.2) hle _).trans ?_
  exact congrArg (valueOn ζ _) (funext fun j => preimageVectorField_restrict f h (v j))

/-- The form on the image with a given pullback. -/
private def pushedForm {W : X.left.Opens} (ζ : TopForm X W) : TopForm Y (f.left ''ᵁ W) :=
  ⟨pushAlternating f ζ, pushAlternating_mem f ζ⟩

private lemma preimageFunctions_valueOn_pushedForm {W : X.left.Opens} (ζ : TopForm X W) {n : ℕ}
    {V : Y.left.Opens} (hV : V ≤ f.left ''ᵁ W ⊓ dimensionLocus Y n) (v : Fin n → vectorFields Y V) :
    preimageFunctions f (hV.trans inf_le_left) (valueOn (pushedForm f ζ) hV v) =
      valueOn ζ (preimage_le_inf f hV) fun j => preimageVectorField f V (v j) :=
  preimageFunctions_pushAlternating f ζ ⟨n, V, hV⟩ (preimage_le_inf f hV) v

/-- **Every form on an open is the pullback of a form on its image.** -/
theorem openFormPull_surjective (W : X.left.Opens) :
    Function.Surjective (openFormPull f (le_preimage_image f W)) := by
  intro ζ
  refine ⟨pushedForm f ζ, ?_⟩
  refine ext_valueOn fun n W' hW v => (imageFunctions f W').injective ?_
  have hV : f.left ''ᵁ W' ≤ f.left ''ᵁ W ⊓ dimensionLocus Y n :=
    le_inf (Scheme.Hom.image_mono f.left (hW.trans inf_le_left))
      (image_le_dimensionLocus f (hW.trans inf_le_right))
  refine (imageFunctions_valueOn_pulledForm f (le_preimage_image f W) _ hW hV v).trans ?_
  refine (preimageFunctions f (hV.trans inf_le_left)).injective ?_
  refine (preimageFunctions_valueOn_pushedForm f ζ hV fun j => openVectorField f W' (v j)).trans ?_
  have hle : f.left ⁻¹ᵁ f.left ''ᵁ W' ≤ W' := (Scheme.Hom.preimage_image_eq f.left W').le
  have e : ∀ a : Γ(X.left, W'), restrictSections X hle a =
      preimageFunctions f (hV.trans inf_le_left) (imageFunctions f W' a) := fun a =>
    (congrArg (restrictSections X hle) (pullbackSections_imageFunctions f W' a).symm).trans
      ((restrictSections_pullbackSections f (le_preimage_image f W') le_rfl hle le_rfl _).trans
        (congrArg (pullbackSections f le_rfl) (restrictSections_self Y _ _)))
  refine Eq.trans ?_ (e (valueOn ζ hW v))
  refine Eq.trans ?_ (restrict_valueOn ζ hW (preimage_le_inf f hV) hle v).symm
  refine congrArg (valueOn ζ _) (funext fun j =>
    (openVectorField f (f.left ⁻¹ᵁ f.left ''ᵁ W')).injective ?_)
  exact (openVectorField_preimageVectorField f _ _).trans (openVectorField_restrict f hle (v j))

/-- The identification of functions takes Lie derivatives of alternating forms to Lie
derivatives. -/
private lemma imageFunctions_lieForm {W : X.left.Opens} {n : ℕ} (θ : vectorFields X W)
    (ω : vectorFields X W [⋀^Fin n]→ₗ[Γ(X.left, W)] Γ(X.left, W))
    (ω' : vectorFields Y (f.left ''ᵁ W) [⋀^Fin n]→ₗ[Γ(Y.left, f.left ''ᵁ W)]
      Γ(Y.left, f.left ''ᵁ W))
    (hω : ∀ v, imageFunctions f W (ω v) = ω' fun j => openVectorField f W (v j))
    (v : Fin n → vectorFields X W) :
    imageFunctions f W (lieForm θ ω v) =
      lieForm (openVectorField f W θ) ω' fun j => openVectorField f W (v j) :=
  map_alternatingDerivative _ _ _ _ ω _ _ _ _ ω'
    (imageFunctions f W).toAlgHom.toRingHom.toAddMonoidHom (openVectorField f W)
    (imageFunctions_vectorFieldApply f θ) (openVectorField_bracket f θ) hω v

/-- **The pullback of forms takes Lie derivatives to Lie derivatives.** -/
theorem openFormPull_lieDerivative {W : X.left.Opens} {V : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ V) (θ : vectorFields X W) (θ' : vectorFields Y V)
    (hθ : restrictVectorField (image_le_of_le_preimage f h) θ' = openVectorField f W θ)
    (η : TopForm Y V) :
    openFormPull f h (TopForm.lieDerivative θ' η) =
      TopForm.lieDerivative θ (openFormPull f h η) := by
  refine ext_valueOn fun n W' hW v => (imageFunctions f W').injective ?_
  have hV : f.left ''ᵁ W' ≤ V ⊓ dimensionLocus Y n :=
    le_inf (image_le_of_le_preimage f ((hW.trans inf_le_left).trans h))
      (image_le_dimensionLocus f (hW.trans inf_le_right))
  refine (imageFunctions_valueOn_pulledForm f h _ hW hV v).trans ?_
  have hpart : restrictVectorField (hV.trans inf_le_left) θ' =
      openVectorField f W' (restrictVectorField (hW.trans inf_le_left) θ) :=
    (restrictVectorField_trans (image_le_of_le_preimage f h)
      (Scheme.Hom.image_mono f.left (hW.trans inf_le_left)) θ').symm.trans
      ((congrArg (restrictVectorField _) hθ).trans
        (openVectorField_restrict f (hW.trans inf_le_left) θ))
  refine (valueOn_lieDerivative η θ' hV _).trans (Eq.trans ?_
    ((congrArg (imageFunctions f W') (valueOn_lieDerivative (pulledForm f h η) θ hW v)).trans
      (imageFunctions_lieForm f (restrictVectorField (hW.trans inf_le_left) θ)
        (evalOn (pulledForm f h η) hW) (evalOn η hV)
        (fun w => imageFunctions_valueOn_pulledForm f h η hW hV w) v)).symm)
  exact congrArg (fun ξ => lieForm ξ (evalOn η hV) fun j => openVectorField f W' (v j)) hpart

/-- A form on the image is determined by its pullback. -/
theorem openFormPull_injective (W : X.left.Opens) :
    Function.Injective (openFormPull f (le_preimage_image f W)) := by
  intro η ζ h
  refine ext_valueOn fun n V hV v => ?_
  obtain ⟨W', rfl⟩ : ∃ W', f.left ''ᵁ W' = V := ⟨f.left ⁻¹ᵁ V, le_antisymm
    (image_le_of_le_preimage f le_rfl) (le_image_preimage f (hV.trans inf_le_left))⟩
  have hW : W' ≤ W ⊓ dimensionLocus X n :=
    (f.left.preimage_image_eq W').ge.trans (preimage_le_inf f hV)
  obtain ⟨u, rfl⟩ : ∃ u : Fin n → vectorFields X W', (fun j => openVectorField f W' (u j)) = v :=
    ⟨fun j => (openVectorField f W').symm (v j),
      funext fun j => (openVectorField f W').apply_symm_apply (v j)⟩
  exact (imageFunctions_valueOn_pulledForm f (le_preimage_image f W) η hW hV u).symm.trans
    ((congrArg (fun ξ : TopForm X W => imageFunctions f W' (valueOn ξ hW u)) h).trans
      (imageFunctions_valueOn_pulledForm f (le_preimage_image f W) ζ hW hV u))

/-- **The pullback of forms from the image of an open is bijective.** -/
theorem openFormPull_bijective (W : X.left.Opens) :
    Function.Bijective (openFormPull f (le_preimage_image f W)) :=
  ⟨openFormPull_injective f W, openFormPull_surjective f W⟩

end ClassicalLanglands
