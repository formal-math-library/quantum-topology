import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Widesubcategory

universe w v u

open CategoryTheory Limits MonoidalCategory Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- `TwArr(C)`: objects are the arrows `φ : I → J` of `C`.
See more: agkrrv-restricted-variation, §11.1.1, unnumbered.
Catalogue: rt-not-twisted-arrow-category. -/
structure TwArr (C : Type u) [Category.{v} C] where
  arr : Arrow C

/-- A morphism `(I₁ → J₁) ⟶ (I₂ → J₂)`: `ψ_I : I₁ → I₂`, `ψ_J : J₂ → J₁`, `φ₁ = ψ_I ≫ φ₂ ≫ ψ_J`.
See more: agkrrv-restricted-variation, §11.1.1, unnumbered.
Catalogue: rt-not-twisted-arrow-category. -/
@[ext]
structure TwArr.Hom (f g : TwArr C) where
  src : f.arr.left ⟶ g.arr.left
  tgt : g.arr.right ⟶ f.arr.right
  w : f.arr.hom = src ≫ g.arr.hom ≫ tgt

/-- The twisted arrow category `TwArr(C)`, composition of squares.
See more: agkrrv-restricted-variation, §11.1.1, unnumbered.
Catalogue: rt-not-twisted-arrow-category. -/
instance TwArr.category : Category (TwArr C) where
  Hom := TwArr.Hom
  id f := ⟨𝟙 _, 𝟙 _, by simp only [Category.id_comp, Category.comp_id]⟩
  comp a b := ⟨a.src ≫ b.src, b.tgt ≫ a.tgt, by simp only [a.w, b.w, Category.assoc]⟩
  id_comp a := TwArr.Hom.ext (Category.id_comp _) (Category.comp_id _)
  comp_id a := TwArr.Hom.ext (Category.comp_id _) (Category.id_comp _)
  assoc a b c := TwArr.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm

/-- `TwArr(C) ⥤ C × Cᵒᵖ`, `(I → J) ↦ (I, J)`.
See more: agkrrv-restricted-variation, §11.1.1, unnumbered.
Catalogue: rt-not-twisted-arrow-category. -/
def TwArr.proj : TwArr C ⥤ C × Cᵒᵖ where
  obj f := (f.arr.left, op f.arr.right)
  map a := (a.src, a.tgt.op)

/-- The finite sets `{0, …, n - 1}` (Mathlib's skeleton of `fSet`) and the surjections (the
epimorphisms).
See more: ben-zvi-sakellaridis-venkatesh-relative, §16.1.5, unnumbered.
See more: glc-ii-kac-moody-fle, §B.10.4, unnumbered.
Catalogue: rt-con-category-sheaves-ran-space-shv. -/
abbrev _root_.FintypeCat.Surj :=
  WideSubcategory (MorphismProperty.epimorphisms FintypeCat.Skeleton.{0})

/-- `fSet^surj` without the empty set, indexing `Ran = colim_I X^I`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §16.1.5, unnumbered.
See more: glc-ii-kac-moody-fle, §B.1.3, §B.10.4, unnumbered.
Catalogue: rt-con-category-sheaves-ran-space-shv. -/
abbrev _root_.FintypeCat.NonemptySurj :=
  ObjectProperty.FullSubcategory fun I : FintypeCat.Surj => 0 < I.obj.len

/-- A commutative algebra `C` of a symmetric monoidal `𝒞` as `I ↦ C^{⊗I}`, with multiplication
`mult_φ = pow φ` along the fibres of `φ`: a strong symmetric monoidal functor `(fSet, ⊔) ⥤ (𝒞, ⊗)`,
i.e. `C^{⊗∅} ≅ 𝟙`, `C^{⊗(I ⊔ J)} ≅ C^{⊗I} ⊗ C^{⊗J}` natural in `I` and `J`, unital, associative
and compatible with the symmetries.
See more: agkrrv-restricted-variation, §11.1.1, equation (11.1).
Catalogue: rt-con-diagram-twarr-dgcat-c-i-shv-used-define-rep-ran. -/
structure TensorPowers (𝒞 : Type u) [Category.{v} 𝒞] [MonoidalCategory 𝒞]
    [SymmetricCategory 𝒞] where
  pow : FintypeCat.{0} ⥤ 𝒞
  powEmpty : pow.obj (FintypeCat.of PEmpty) ≅ 𝟙_ 𝒞
  powSum (I J : FintypeCat.{0}) : pow.obj (FintypeCat.of (I ⊕ J)) ≅ pow.obj I ⊗ pow.obj J
  powSum_natural {I I' J J' : FintypeCat.{0}} (f : I ⟶ I') (g : J ⟶ J') :
    pow.map (FintypeCat.homMk (X := .of (I ⊕ J)) (Y := .of (I' ⊕ J')) (Sum.map f g)) ≫
        (powSum I' J').hom =
      (powSum I J).hom ≫ (pow.map f ⊗ₘ pow.map g)
  powSum_leftUnitality (I : FintypeCat.{0}) :
    pow.map (FintypeCat.homMk (X := .of (FintypeCat.of PEmpty ⊕ I)) (Y := I)
        (Sum.elim PEmpty.elim id)) =
      (powSum (.of PEmpty) I).hom ≫ (powEmpty.hom ▷ pow.obj I) ≫ (λ_ (pow.obj I)).hom
  powSum_associativity (I J K : FintypeCat.{0}) :
    pow.map (FintypeCat.homMk (X := .of (FintypeCat.of (I ⊕ J) ⊕ K))
        (Y := .of (I ⊕ FintypeCat.of (J ⊕ K))) (Equiv.sumAssoc I J K)) ≫
        (powSum I (.of (J ⊕ K))).hom ≫ (pow.obj I ◁ (powSum J K).hom) =
      (powSum (.of (I ⊕ J)) K).hom ≫ ((powSum I J).hom ▷ pow.obj K) ≫
        (α_ (pow.obj I) (pow.obj J) (pow.obj K)).hom
  powSum_symmetry (I J : FintypeCat.{0}) :
    pow.map (FintypeCat.homMk (X := .of (I ⊕ J)) (Y := .of (J ⊕ I)) Sum.swap) ≫
        (powSum J I).hom =
      (powSum I J).hom ≫ (β_ (pow.obj I) (pow.obj J)).hom

/-- `J ↦ X^J = ∏_J X`, `φ : J₂ → J₁` to the diagonal `diag_φ : X^{J₁} → X^{J₂}`, `x ↦ x ∘ φ`.
See more: gaitsgory-recent-progress-bourbaki, §2.2.4.
See more: agkrrv-restricted-variation, §11.1.1, equation (11.5).
Catalogue: rt-con-pushforward-tuple-representations-along-surjection-finite-se. -/
noncomputable def Limits.diagonalPowers {𝒮 : Type u} [Category.{v} 𝒮] [HasFiniteProducts 𝒮]
    (X : 𝒮) : FintypeCat.{0}ᵒᵖ ⥤ 𝒮 where
  obj J := ∏ᶜ fun _ : J.unop => X
  map φ := Pi.lift fun j => Pi.π (fun _ => X) (φ.unop j)
  map_id J := Pi.hom_ext _ _ fun j => by
    simp only [Pi.lift_π, unop_id, FintypeCat.id_apply, Category.id_comp]
  map_comp φ ψ := Pi.hom_ext _ _ fun j => by
    simp only [Pi.lift_π, unop_comp, FintypeCat.comp_apply, Category.assoc]

/-- `V_J = φ(V_I)`: `V_j = ⊗_{i ∈ φ⁻¹(j)} V_i` (in some order of `φ⁻¹(j)`; `𝟙` if it is empty).
See more: gaitsgory-recent-progress-bourbaki, §2.2.4.
Catalogue: rt-con-pushforward-tuple-representations-along-surjection-finite-se. -/
noncomputable def MonoidalCategory.tensorAlongFibres [MonoidalCategory C] {I J : Type*} [Fintype I]
    [DecidableEq J] (φ : I → J) (V : I → C) (j : J) : C :=
  (((Finset.univ.filter fun i => φ i = j).toList.map V).foldr (· ⊗ ·) (𝟙_ C))

end CategoryTheory

namespace AlgebraicGeometry.Ran

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞] {𝒮 : Type*}
  [Category 𝒮] [HasFiniteProducts 𝒮]

/-- The diagram (11.1), `(I → J) ↦ C^{⊗I} ⊗ Shv(X^J)`, on morphisms `mult_{ψ_I} ⊗ (Δ_{ψ_J})_*`,
over the finite sets `{0, …, n - 1}`.
See more: agkrrv-restricted-variation, §11.1.1, equation (11.1).
Catalogue: rt-con-diagram-twarr-dgcat-c-i-shv-used-define-rep-ran. -/
noncomputable def twArrDiagram (C : TensorPowers 𝒞) (Shv : 𝒮 ⥤ 𝒞) (X : 𝒮) :
    TwArr FintypeCat.Skeleton.{0} ⥤ 𝒞 :=
  TwArr.proj ⋙ (FintypeCat.Skeleton.incl ⋙ C.pow).prod
    (FintypeCat.Skeleton.incl.op ⋙ diagonalPowers X ⋙ Shv) ⋙ tensor 𝒞

/-- `C_Ran := colim_{(I → J) ∈ TwArr(fSet)} C^{⊗I} ⊗ Shv(X^J)` (`X` not assumed proper).
See more: agkrrv-restricted-variation, §11.1.2, unnumbered.
Catalogue: rt-con-category-c-ran. -/
noncomputable def cRan [HasColimitsOfShape (TwArr FintypeCat.Skeleton.{0}) 𝒞]
    (C : TensorPowers 𝒞) (Shv : 𝒮 ⥤ 𝒞) (X : 𝒮) : 𝒞 :=
  colimit (twArrDiagram C Shv X)

/-- `SHV(Ran_Σ) := colim_I SHV(Σ^I)` over non-empty finite sets and surjections, along diagonals.
See more: ben-zvi-sakellaridis-venkatesh-relative, §16.1.5, unnumbered.
Catalogue: rt-con-category-sheaves-ran-space-shv. -/
noncomputable def sheaves {𝒟 : Type*} [Category 𝒟] [HasColimitsOfShape FintypeCat.NonemptySurjᵒᵖ 𝒟]
    (Shv : 𝒮 ⥤ 𝒟) (X : 𝒮) : 𝒟 :=
  colimit (((ObjectProperty.ι _ : FintypeCat.NonemptySurj ⥤ FintypeCat.Surj) ⋙
    wideSubcategoryInclusion _ ⋙ FintypeCat.Skeleton.incl).op ⋙ diagonalPowers X ⋙ Shv)

end AlgebraicGeometry.Ran

namespace AlgebraicGeometry

open ComplementaryLemmas CartesianMonoidalCategory

variable {k : Type u} [Field k]

/-- The product `N₁ × N₂ ⊆ T*(Y₁ × Y₂) = T*Y₁ × T*Y₂` of sets of cotangent vectors: the sums of a
covector of `N₁` and a covector of `N₂`, pulled back along the projections. -/
def _root_.ComplementaryLemmas.CotangentVector.prod {Y₁ Y₂ : Over (Spec (.of k))}
    (N₁ : Set (CotangentVector Y₁)) (N₂ : Set (CotangentVector Y₂)) :
    Set (CotangentVector (Y₁ ⊗ Y₂)) :=
  {v | ∃ (ξ₁ : CotangentSpace (v.point ≫ fst Y₁ Y₂)) (ξ₂ : CotangentSpace (v.point ≫ snd Y₁ Y₂)),
    ⟨_, ξ₁⟩ ∈ N₁ ∧ ⟨_, ξ₂⟩ ∈ N₂ ∧
      v.covector = codifferential (fst Y₁ Y₂) v.point ξ₁ + codifferential (snd Y₁ Y₂) v.point ξ₂}

variable {P : MicrolocalSheafTheory.{w, v, u} k}

/-- `Shv_N(Y) ⊆ Shv(Y)`: the sheaves with `SingSupp(F) ⊆ N`.
See more: agkrrv-restricted-variation, §E.7.3, unnumbered, functor (E.12).
Catalogue: rt-con-functor-shv-n1-shv-n2-shv-n1-n2. -/
def MicrolocalSheafTheory.withSingSupp (P : MicrolocalSheafTheory.{w, v, u} k)
    {Y : Over (Spec (.of k))} (N : Set (CotangentVector Y)) : ObjectProperty (P.Shv Y) :=
  fun F => P.singSupp F ⊆ N

set_option linter.checkUnivs false in
/-- External products on a microlocal sheaf theory:
`⊠ : Shv(Y₁) × Shv(Y₂) ⥤ Shv(Y₁ × Y₂)` with `SingSupp(F₁ ⊠ F₂) = SingSupp(F₁) × SingSupp(F₂)`.
See more: agkrrv-restricted-variation, §E.7.3, unnumbered, functor (E.12).
Catalogue: rt-con-functor-shv-n1-shv-n2-shv-n1-n2. -/
structure SingSuppExternalProduct (P : MicrolocalSheafTheory.{w, v, u} k) where
  extProd (Y₁ Y₂ : Over (Spec (.of k))) : P.Shv Y₁ × P.Shv Y₂ ⥤ P.Shv (Y₁ ⊗ Y₂)
  singSupp_extProd {Y₁ Y₂ : Over (Spec (.of k))} (F₁ : P.Shv Y₁) (F₂ : P.Shv Y₂) :
    P.singSupp ((extProd Y₁ Y₂).obj (F₁, F₂)) = CotangentVector.prod (P.singSupp F₁) (P.singSupp F₂)

/-- The functor (E.12) `Shv_{N₁}(Y₁) ⊗ Shv_{N₂}(Y₂) → Shv_{N₁×N₂}(Y₁ × Y₂)`, `F₁, F₂ ↦ F₁ ⊠ F₂`,
for closed conical `Nᵢ ⊆ T*Yᵢ`.
See more: agkrrv-restricted-variation, §E.7.3, unnumbered, functor (E.12).
Catalogue: rt-con-functor-shv-n1-shv-n2-shv-n1-n2. -/
noncomputable def SingSuppExternalProduct.boxProd (M : SingSuppExternalProduct P)
    {Y₁ Y₂ : Over (Spec (.of k))}
    (N₁ : {N : Set (CotangentVector Y₁) // IsClosed N ∧ MicrolocalSheafTheory.IsConical N})
    (N₂ : {N : Set (CotangentVector Y₂) // IsClosed N ∧ MicrolocalSheafTheory.IsConical N}) :
    (P.withSingSupp N₁.1).FullSubcategory × (P.withSingSupp N₂.1).FullSubcategory ⥤
      (P.withSingSupp (CotangentVector.prod N₁.1 N₂.1)).FullSubcategory :=
  ObjectProperty.lift _ ((ObjectProperty.ι _).prod (ObjectProperty.ι _) ⋙ M.extProd Y₁ Y₂)
    fun F => (M.singSupp_extProd _ _).subset.trans fun _ ⟨ξ₁, ξ₂, h₁, h₂, h⟩ =>
      ⟨ξ₁, ξ₂, F.1.property h₁, F.2.property h₂, h⟩

/-- `SHV^B(X) := colim_Λ SHV^B_Λ(X)` (in presentable categories): the localizing subcategory of
`Shv^all(X)` generated by the sheaves with singular support in some conical Lagrangian `Λ ⊆ T*X`,
i.e. the intersection of the triangulated subcategories closed under small coproducts that contain
them.
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.4.3, equation (B.2).
Catalogue: rt-con-betti-sheaves-shv-b-colimit-conical-algebraic-lagrangians. -/
def BettiSheafTheory.bettiSheaves (e : Type) [Field e] {X : Over (Spec (.of ℂ))}
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} e)
      (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom)))] :
    ObjectProperty (Scheme.AllSheaves.{w} e X.left X.hom) :=
  sInf {Q | Q.IsTriangulated ∧ (∀ ι : Type, Q.IsClosedUnderColimitsOfShape (Discrete ι)) ∧
    (fun F => ∃ Λ, withSingSupp e Λ F) ≤ Q}

end AlgebraicGeometry
