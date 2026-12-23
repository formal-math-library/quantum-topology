/-
Kan's anodyne extensions form a class of anodyne extensions for the cylinder with the 1-simplex.
-/
import Canon.CategoryTheory.Homotopical.Cisinski
import Canon.Lemmas.ComplementaryLemmas.ExactCylinder
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Limits.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# The cylinder of simplicial sets

Kan's anodyne extensions are a class of anodyne extensions in the sense of Cisinski for the cylinder
`X ↦ X ⊗ Δ[1]`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace ComplementaryLemmas

noncomputable section

/-- The vertex `i` of the 1-simplex, as a map from the point. -/
abbrev vertexMap (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)

/-- The inclusion of a vertex of the 1-simplex is an anodyne extension. -/
theorem anodyneExtensions_vertexMap (i : Fin 2) : SSet.anodyneExtensions (vertexMap.{u} i) := by
  intro E B p hp
  rw [← HomotopicalAlgebra.fibration_iff] at hp
  refine ⟨fun {t b} sq => ?_⟩
  have hne : ∀ j : Fin 2, j ≠ i → j = i.rev := by fin_cases i <;> decide
  have hδ : (SSet.stdSimplex.δ i.rev : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = vertexMap i := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    fin_cases i <;> fin_cases k <;> rfl
  have hf : SSet.horn.IsCompatible (X := E) (i := i) fun _ _ => t := by
    fin_cases i <;> trivial
  obtain ⟨φ, hφ, hφp⟩ := hf.exists_lift p b fun j hj => by rw [hne j hj, hδ]; exact sq.w
  exact ⟨⟨{ l := φ, fac_left := by rw [← hδ]; exact hφ i.rev (by fin_cases i <;> decide)
            fac_right := hφp }⟩⟩

/-- The product with the point is the given simplicial set. -/
def tensorVertex (X : SSet.{u}) : X ⊗ (Δ[0] : SSet.{u}) ≅ X where
  hom := fst _ _
  inv := lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
  hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (by simp) SSet.stdSimplex.ext₀

section

variable {A B K L P R Q : SSet.{u}} {b : A ⟶ B} {j : K ⟶ L} (eK : K ⊗ A ≅ P) (eL : L ⊗ A ≅ R)
  {p : P ⟶ R} {k : P ⟶ K ⊗ B} {inl : K ⊗ B ⟶ Q} {inr : R ⟶ Q} (hQ : IsPushout k p inl inr)
  (q : Q ⟶ L ⊗ B)

/-- A pushout-product whose corner `j ⊗ A` is replaced by an isomorphic map `p`. -/
@[simps]
def pushoutObjObjOfIso (hp : j ▷ A ≫ eL.hom = eK.hom ≫ p) (hk : eK.hom ≫ k = K ◁ b)
    (hl : inl ≫ q = j ▷ B) (hr : eL.hom ≫ inr ≫ q = L ◁ b) :
    (curriedTensor SSet.{u}).PushoutObjObj j b where
  pt := Q
  inl := eL.hom ≫ inr
  inr := inl
  isPushout := hQ.flip.of_iso eK.symm eL.symm (Iso.refl _) (Iso.refl _)
    (by simp [Iso.eq_inv_comp, ← reassoc_of% hp]) (by simp [← hk]) (by simp) (by simp)
  ι := q
  inl_ι := by simpa using hr
  inr_ι := hl

end

/-- The map `I ⊗ K ∪ {0} ⊗ L ⟶ I ⊗ L` of a monomorphism is an anodyne extension. -/
theorem anodyneExtensions_endUnion₀ {K L : SSet.{u}} (j : K ⟶ L) [Mono j] :
    SSet.anodyneExtensions (endUnion end₀.{u} j) :=
  SSet.anodyneExtensions_pushoutObjObjι (i := j) (pushoutObjObjOfIso (b := vertexMap 0)
    (tensorVertex K) (tensorVertex L) (IsPushout.of_hasPushout (end₀.app K) j) (endUnion end₀ j)
    rfl rfl (pushout.inl_desc _ _ _) (by rw [endUnion, pushout.inr_desc]; rfl))
    (anodyneExtensions_vertexMap 0)

/-- The map `I ⊗ K ∪ {1} ⊗ L ⟶ I ⊗ L` of a monomorphism is an anodyne extension. -/
theorem anodyneExtensions_endUnion₁ {K L : SSet.{u}} (j : K ⟶ L) [Mono j] :
    SSet.anodyneExtensions (endUnion end₁.{u} j) :=
  SSet.anodyneExtensions_pushoutObjObjι (i := j) (pushoutObjObjOfIso (b := vertexMap 1)
    (tensorVertex K) (tensorVertex L) (IsPushout.of_hasPushout (end₁.app K) j) (endUnion end₁ j)
    rfl rfl (pushout.inl_desc _ _ _) (by rw [endUnion, pushout.inr_desc]; rfl))
    (anodyneExtensions_vertexMap 1)

/-- The product with two points is the coproduct of two copies. -/
def tensorVertices (X : SSet.{u}) : X ⊗ ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ≅ X ⨿ X :=
  (PreservesColimitPair.iso (tensorLeft X) Δ[0] Δ[0]).symm ≪≫
    coprod.mapIso (tensorVertex X) (tensorVertex X)

/-- The first copy in the product with two points. -/
@[reassoc]
theorem inl_tensorVertices (X : SSet.{u}) : X ◁ (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) ≫
    (tensorVertices X).hom = (tensorVertex X).hom ≫ coprod.inl := by
  have h : X ◁ (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) ≫
      (PreservesColimitPair.iso (tensorLeft X) Δ[0] Δ[0]).inv = coprod.inl := by
    rw [Iso.comp_inv_eq]
    exact (coprodComparison_inl (F := tensorLeft X)).symm
  simp [tensorVertices, reassoc_of% h]

/-- The second copy in the product with two points. -/
@[reassoc]
theorem inr_tensorVertices (X : SSet.{u}) : X ◁ (coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) ≫
    (tensorVertices X).hom = (tensorVertex X).hom ≫ coprod.inr := by
  have h : X ◁ (coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) ≫
      (PreservesColimitPair.iso (tensorLeft X) Δ[0] Δ[0]).inv = coprod.inr := by
    rw [Iso.comp_inv_eq]
    exact (coprodComparison_inr (F := tensorLeft X)).symm
  simp [tensorVertices, reassoc_of% h]

/-- Maps out of the product with two points are determined by the two copies. -/
theorem tensorVertices_hom_ext {X Y : SSet.{u}} {f g : X ⊗ ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ Y}
    (hl : X ◁ coprod.inl ≫ f = X ◁ coprod.inl ≫ g) (hr : X ◁ coprod.inr ≫ f = X ◁ coprod.inr ≫ g) :
    f = g := by
  rw [← cancel_epi (PreservesColimitPair.iso (tensorLeft X) Δ[0] Δ[0]).hom]
  refine coprod.hom_ext ?_ ?_
  · rw [PreservesColimitPair.iso_hom, coprodComparison_inl_assoc, coprodComparison_inl_assoc]
    exact hl
  · rw [PreservesColimitPair.iso_hom, coprodComparison_inr_assoc, coprodComparison_inr_assoc]
    exact hr

instance (i : Fin 2) : Mono (vertexMap.{u} i) :=
  ⟨fun _ _ _ => SSet.stdSimplex.ext₀⟩

instance : Mono (coprod.desc (vertexMap.{u} 0) (vertexMap 1)) :=
  mono_coprod_desc _ _ fun ⟨k⟩ x y h => by
    induction k using SimplexCategory.rec with | _ m
    have h' : (0 : Fin 2) = 1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋m⦌ => z 0) h
    simp at h'

/-- The map `I ⊗ K ∪ ∂I ⊗ L ⟶ I ⊗ L` of an anodyne extension is an anodyne extension. -/
theorem anodyneExtensions_boundaryUnion {K L : SSet.{u}} (j : K ⟶ L)
    (hj : SSet.anodyneExtensions j) : SSet.anodyneExtensions (boundaryUnion end₀.{u} end₁ j) := by
  refine SSet.anodyneExtensions_pushoutObjObjι' (i := j) (pushoutObjObjOfIso
    (b := coprod.desc (vertexMap.{u} 0) (vertexMap 1)) (tensorVertices K) (tensorVertices L)
    (IsPushout.of_hasPushout (coprod.desc (end₀.app K) (end₁.app K)) (coprod.map j j))
    (boundaryUnion end₀ end₁ j)
    (tensorVertices_hom_ext ?_ ?_)
    (tensorVertices_hom_ext ?_ ?_)
    (pushout.inl_desc _ _ _)
    (tensorVertices_hom_ext ?_ ?_)) hj
  · rw [inl_tensorVertices_assoc, whisker_exchange_assoc, inl_tensorVertices, coprod.inl_map]; rfl
  · rw [inr_tensorVertices_assoc, whisker_exchange_assoc, inr_tensorVertices, coprod.inr_map]; rfl
  · rw [inl_tensorVertices_assoc, coprod.inl_desc, ← whiskerLeft_comp, coprod.inl_desc]; rfl
  · rw [inr_tensorVertices_assoc, coprod.inr_desc, ← whiskerLeft_comp, coprod.inr_desc]; rfl
  · rw [inl_tensorVertices_assoc, boundaryUnion, pushout.inr_desc, coprod.inl_desc,
      ← whiskerLeft_comp, coprod.inl_desc]; rfl
  · rw [inr_tensorVertices_assoc, boundaryUnion, pushout.inr_desc, coprod.inr_desc,
      ← whiskerLeft_comp, coprod.inr_desc]; rfl

/-- Kan's anodyne extensions are a class of anodyne extensions for the cylinder `X ↦ X ⊗ Δ[1]`. -/
instance : IsAnodyneClass end₀.{u} end₁ SSet.anodyneExtensions where
  exists_generators := ⟨SSet.modelCategoryQuillen.J, inferInstance,
    SSet.modelCategoryQuillen.J_le_monomorphisms, SSet.anodyneExtensions_eq_llp_rlp.symm⟩
  endUnion₀ j _ := anodyneExtensions_endUnion₀ j
  endUnion₁ j _ := anodyneExtensions_endUnion₁ j
  boundaryUnion j hj := anodyneExtensions_boundaryUnion j hj

end

end ComplementaryLemmas
