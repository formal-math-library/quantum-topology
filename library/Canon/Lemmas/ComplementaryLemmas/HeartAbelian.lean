import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# The heart of a t-structure is abelian

The heart of a t-structure on a triangulated category is an abelian category, and its short exact
sequences are the distinguished triangles with all three vertices in the heart.

## Main definitions and results

* `ComplementaryLemmas.HeartAbelian.abelian t H`: a heart `H` of `t` is abelian.
* `ComplementaryLemmas.HeartAbelian.abelianFullSubcategory t`: the full subcategory of the objects that are
  both connective and coconnective is abelian.
* `ComplementaryLemmas.HeartAbelian.shortExact_iff`: the short exact sequences of a heart.

## See more

* A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, 1.3.6.
-/

universe v' u' v u

open CategoryTheory Limits Pretriangulated Triangulated ZeroObject

namespace ComplementaryLemmas.HeartAbelian

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

instance : t.heart.IsClosedUnderFiniteProducts :=
  have : t.heart.ContainsZero :=
    ⟨⟨0, isZero_zero C, (t.mem_heart_iff 0).2 ⟨inferInstance, inferInstance⟩⟩⟩
  have : t.heart.IsClosedUnderBinaryProducts := ⟨by
    rintro X ⟨p⟩
    have h₁ := (t.mem_heart_iff _).1 (p.prop_diag_obj (.mk .left))
    have h₂ := (t.mem_heart_iff _).1 (p.prop_diag_obj (.mk .right))
    refine t.heart.prop_of_iso (IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)) ?_
    have hT :=
      binaryProductTriangle_distinguished (p.diag.obj (.mk .left)) (p.diag.obj (.mk .right))
    exact (t.mem_heart_iff _).2 ⟨t.isLE₂ _ hT 0 h₁.1 h₂.1, t.isGE₂ _ hT 0 h₁.2 h₂.2⟩⟩
  .mk'

variable (H : Type u') [Category.{v'} H] [Preadditive H] [t.Heart H]

/-- There are no morphisms of negative degree between objects of the heart. -/
theorem hom_shift_eq_zero ⦃X Y : H⦄ ⦃n : ℤ⦄ (f : t.ιHeart.obj X ⟶ (t.ιHeart.obj Y)⟦n⟧)
    (hn : n < 0) : f = 0 :=
  have : t.IsGE ((t.ιHeart.obj Y)⟦n⟧) (-n) := t.isGE_shift _ 0 n (-n)
  t.zero f 0 (-n)

include t in
/-- The heart has finite products. -/
theorem hasFiniteProducts : HasFiniteProducts H := by
  let F : H ⥤ t.heart.FullSubcategory := t.heart.lift t.ιHeart fun X => t.ιHeart_obj_mem X
  have : F.EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨e⟩⟩ : t.ιHeart.essImage Y.1 := by
      rw [t.essImage_ιHeart H]
      exact Y.2
    exact ⟨X, ⟨t.heart.isoMk e⟩⟩⟩
  have : F.IsEquivalence := { }
  exact ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence F⟩

/-- Every morphism of the heart is admissible: the truncation triangle of its cone has its two outer
vertices in the heart, up to a shift. -/
theorem admissibleMorphism_eq_top :
    AbelianSubcategory.admissibleMorphism (t.ιHeart (H := H)) = ⊤ := by
  ext X Y f
  refine ⟨fun _ => trivial, fun _ S g h hT => ?_⟩
  have hTr := rot_of_distTriang _ hT
  have h₁ : t.IsLE ((t.ιHeart.obj X)⟦(1 : ℤ)⟧) (-1) := t.isLE_shift _ 0 1 (-1)
  have h₂ : t.IsLE ((t.ιHeart.obj X)⟦(1 : ℤ)⟧) 0 := t.isLE_of_le _ (-1) 0
  have h₃ : t.IsGE ((t.ιHeart.obj X)⟦(1 : ℤ)⟧) (-1) := t.isGE_shift _ 0 1 (-1)
  have h₄ : t.IsGE (t.ιHeart.obj Y) (-1) := t.isGE_of_ge _ (-1) 0
  have hS : t.IsLE S 0 := t.isLE₂ _ hTr 0 (inferInstanceAs (t.IsLE (t.ιHeart.obj Y) 0)) h₂
  have hS' : t.IsGE S (-1) := t.isGE₂ _ hTr (-1) h₄ h₃
  obtain ⟨U, V, hU, hV, α, β, γ, hUV⟩ := t.exists_triangle S (-1) 0 (by lia)
  have hU : t.IsLE U (-1) := ⟨hU⟩
  have hV : t.IsGE V 0 := ⟨hV⟩
  have h₅ : t.IsGE (V⟦(-1 : ℤ)⟧) 1 := t.isGE_shift V 0 (-1) 1
  have h₆ : t.IsGE (V⟦(-1 : ℤ)⟧) (-1) := t.isGE_of_ge _ (-1) 1
  have hU' : t.IsGE U (-1) := t.isGE₂ _ (inv_rot_of_distTriang _ hUV) (-1) h₆ hS'
  have h₇ : t.IsLE (U⟦(1 : ℤ)⟧) (-2) := t.isLE_shift U (-1) 1 (-2)
  have h₈ : t.IsLE (U⟦(1 : ℤ)⟧) 0 := t.isLE_of_le _ (-2) 0
  have hV' : t.IsLE V 0 := t.isLE₂ _ (rot_of_distTriang _ hUV) 0 hS h₈
  have hK : t.heart (U⟦(-1 : ℤ)⟧) :=
    (t.mem_heart_iff _).2 ⟨t.isLE_shift U (-1) (-1) 0, t.isGE_shift U (-1) (-1) 0⟩
  have hQ : t.heart V := (t.mem_heart_iff _).2 ⟨hV', hV⟩
  rw [← t.essImage_ιHeart H] at hK hQ
  obtain ⟨K, ⟨eK⟩⟩ := hK
  obtain ⟨Q, ⟨eQ⟩⟩ := hQ
  let e : (t.ιHeart.obj K)⟦(1 : ℤ)⟧ ≅ U :=
    (shiftFunctor C (1 : ℤ)).mapIso eK ≪≫ (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by lia)).app U
  refine ⟨K, Q, e.hom ≫ α, β ≫ eQ.inv, eQ.hom ≫ γ ≫ (shiftFunctor C (1 : ℤ)).map e.inv, ?_⟩
  refine isomorphic_distinguished _ hUV _ (Triangle.isoMk _ _ e (Iso.refl _) eQ ?_ ?_ ?_)
  · exact Category.comp_id _
  · change (β ≫ eQ.inv) ≫ eQ.hom = 𝟙 S ≫ β
    simp
  · change (eQ.hom ≫ γ ≫ (shiftFunctor C (1 : ℤ)).map e.inv) ≫
      (shiftFunctor C (1 : ℤ)).map e.hom = eQ.hom ≫ γ
    simp [← Functor.map_comp]

/-- The heart of a t-structure on a triangulated category is abelian. -/
@[instance_reducible]
noncomputable def abelian [IsTriangulated C] : Abelian H :=
  have := hasFiniteProducts t H
  AbelianSubcategory.abelian t.ιHeart (hom_shift_eq_zero t H) (admissibleMorphism_eq_top t H)

/-- The full subcategory of the objects in the heart of a t-structure is abelian. -/
@[instance_reducible]
noncomputable def abelianFullSubcategory [IsTriangulated C] : Abelian t.heart.FullSubcategory :=
  letI := t.hasHeartFullSubcategory
  abelian t t.heart.FullSubcategory

variable {H}

/-- A sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0` in the heart is exact if and only if it can be completed to a
distinguished triangle. -/
theorem shortExact_iff [IsTriangulated C] (S : ShortComplex H) :
    S.ShortExact ↔ ∃ δ : t.ιHeart.obj S.X₃ ⟶ (t.ιHeart.obj S.X₁)⟦(1 : ℤ)⟧,
      Triangle.mk (t.ιHeart.map S.f) (t.ιHeart.map S.g) δ ∈ distTriang C := by
  let := abelian t H
  refine ⟨fun hS => ?_, fun ⟨δ, hT⟩ => ?_⟩
  · have := hS.epi_g
    obtain ⟨K, i, δ, hT⟩ := AbelianSubcategory.exists_distinguished_triangle_of_epi
      (hom_shift_eq_zero t H) (admissibleMorphism_eq_top t H) S.g
    have hi := AbelianSubcategory.isLimitKernelForkOfDistTriang (hom_shift_eq_zero t H) _ _ _ hT
    let e : S.X₁ ≅ K := hS.fIsKernel.conePointUniqueUpToIso hi
    have he : e.hom ≫ i = S.f := hS.fIsKernel.conePointUniqueUpToIso_hom_comp hi .zero
    refine ⟨δ ≫ (shiftFunctor C (1 : ℤ)).map (t.ιHeart.map e.inv), isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (t.ιHeart.mapIso e) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
    · exact (Category.comp_id _).trans
        ((congrArg t.ιHeart.map he).symm.trans (t.ιHeart.map_comp _ _))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · change (δ ≫ (shiftFunctor C (1 : ℤ)).map (t.ιHeart.map e.inv)) ≫
        (shiftFunctor C (1 : ℤ)).map (t.ιHeart.map e.hom) = 𝟙 _ ≫ δ
      simp [← Functor.map_comp]
  · have h₁ := AbelianSubcategory.isLimitKernelForkOfDistTriang (hom_shift_eq_zero t H) _ _ _ hT
    have h₂ := AbelianSubcategory.isColimitCokernelCoforkOfDistTriang (hom_shift_eq_zero t H)
      _ _ _ hT
    exact ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel h₁) (Fork.IsLimit.mono h₁)
      (Cofork.IsColimit.epi h₂)

end ComplementaryLemmas.HeartAbelian
