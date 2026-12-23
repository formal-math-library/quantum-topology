import Canon.LanglandsSatake.ExternalProduct
import Canon.Lemmas.LanglandsSatake.Exact.ProductModule
import Canon.Lemmas.LanglandsSatake.ExternalProduct.AffineSections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.AssociativityComparisons
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Generated
import Canon.Lemmas.LanglandsSatake.ExternalProduct.StructureUnit
import Canon.Lemmas.LanglandsSatake.Fibre.TensorLeftUnit
import Canon.Lemmas.SatakeTheory.ExternalProducts.HomComparison
import Mathlib.Data.Rat.Defs

/-!
# Tests of external products

The external product with a zero module is zero, `M ⊠ O` and `O ⊠ N` are the inverse images of `M`
and `N`, `O ⊠ O` is `O` with the pairing of `a` and `b` the product of their pullbacks, it is not
zero over the point, an external product vanishes off the product of the supports, it is exact in
each variable, and maps out of it are determined by their values on the sections `m ⊠ n`. It keeps
quasi-coherence, commutes with inverse images and is associative, and for coherent `M` and `N` the
maps `M ⊠ N ⟶ M' ⊠ N'` are the tensor product of the maps `M ⟶ M'` and `N ⟶ N'`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

open scoped TensorProduct

namespace LanglandsSatake.ExternalProductTests

attribute [local instance] sectionsAlgebra smooth_prod

section Zero

variable {k : Type} [Field k] (X Y : Over (Spec (CommRingCat.of k)))

/-- An external product with zero on the left is zero. -/
theorem isZero_externalProduct_left {M : SheafOfModules.{0} (differentialOperatorSheaf X)}
    (hM : IsZero M) (N : SheafOfModules.{0} (differentialOperatorSheaf Y)) :
    IsZero (((externalProduct X Y).obj M).obj N) :=
  ((externalProduct X Y).flip.obj N).map_isZero hM

/-- An external product with zero on the right is zero. -/
theorem isZero_externalProduct_right (M : SheafOfModules.{0} (differentialOperatorSheaf X))
    {N : SheafOfModules.{0} (differentialOperatorSheaf Y)} (hN : IsZero N) :
    IsZero (((externalProduct X Y).obj M).obj N) :=
  ((externalProduct X Y).obj M).map_isZero hN

end Zero

section Values

universe u

variable {k : Type u} [Field k] [CharZero k] (X Y : Over (Spec (CommRingCat.of k)))
  [Smooth X.hom] [Smooth Y.hom]

/-- `M ⊠ O` is the inverse image of `M` along the first projection. -/
theorem nonempty_externalProduct_structureModule_right_iso
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty (((externalProduct X Y).obj M).obj (structureModule Y) ≅
      transferPullback (prod.fst : X ⨯ Y ⟶ X) M) :=
  ⟨externalProductStructureIso X Y M⟩

/-- `O ⊠ N` is the inverse image of `N` along the second projection. -/
theorem nonempty_externalProduct_structureModule_left_iso
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Nonempty (((externalProduct X Y).obj (structureModule X)).obj N ≅
      transferPullback (prod.snd : X ⨯ Y ⟶ Y) N) :=
  ⟨(tensorModules (X ⨯ Y)).mapIso
      (Iso.prod (transferPullbackEvalIso (prod.fst : X ⨯ Y ⟶ X)) (Iso.refl _)) ≪≫
    ((tensorFunctorLeftUnit (X := X ⨯ Y)).app _).symm⟩

/-- `O ⊠ O` is `O`, the pairing of `a` and `b` going to the product of their pullbacks along the
two projections. -/
theorem exists_externalProduct_structureModule_iso :
    ∃ e : ((externalProduct X Y).obj (structureModule X)).obj (structureModule Y) ≅
        structureModule (X ⨯ Y),
      ∀ (U : X.left.Opens) (V : Y.left.Opens) (a : Γ(X.left, U)) (b : Γ(Y.left, V)),
        e.hom.val.app
            (op ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V))
            ((externalPairing X Y (structureModule X) (structureModule Y)).app U V a b) =
          pullbackSections (prod.fst : X ⨯ Y ⟶ X) inf_le_left a *
            pullbackSections (prod.snd : X ⨯ Y ⟶ Y) inf_le_right b := by
  refine ⟨externalProductStructureIso X Y (structureModule X) ≪≫
    transferPullbackEvalIso (prod.fst : X ⨯ Y ⟶ X), fun U V a b => ?_⟩
  let p : X ⨯ Y ⟶ X := prod.fst
  let q : X ⨯ Y ⟶ Y := prod.snd
  let W := p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V
  refine (congrArg ((transferPullbackEval p).val.app (op W))
    (externalProductStructureIso_hom_externalPairing X Y (structureModule X) U V a b)).trans ?_
  refine (((transferPullbackEval p).val.app (op W)).hom.map_smul _ _).trans ?_
  refine (congrArg (functionSMul (structureModule (X ⨯ Y))
    (pullbackSections q (inf_le_right : W ≤ q.left ⁻¹ᵁ V) b))
      (transferPullbackEval_transferUnitOn p (inf_le_left : W ≤ p.left ⁻¹ᵁ U) a)).trans ?_
  show restrictSections (X ⨯ Y) le_rfl _ * _ = _
  rw [restrictSections_self, mul_comm]
  rfl

/-- An external product vanishes off the product of closed sets carrying the factors. -/
theorem isZeroOn_externalProduct {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {S : Set X.left} {T : Set Y.left}
    (hS : IsClosed S) (hT : IsClosed T)
    (hM : ∀ V : X.left.Opens, Disjoint (V : Set X.left) S → IsZeroOn M V)
    (hN : ∀ V : Y.left.Opens, Disjoint (V : Set Y.left) T → IsZeroOn N V)
    (V : (X ⨯ Y).left.Opens)
    (hV : Disjoint (V : Set (X ⨯ Y).left)
      ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹' S ∩ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹' T)) :
    IsZeroOn (((externalProduct X Y).obj M).obj N) V :=
  isZeroOn_pairModule _ _ hS hT hM hN V hV

/-- The external product is exact in its second variable. -/
theorem exact_externalProduct_obj (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    PreservesFiniteLimits ((externalProduct X Y).obj M) ∧
      PreservesFiniteColimits ((externalProduct X Y).obj M) :=
  ⟨inferInstance, inferInstance⟩

/-- The external product is exact in its first variable. -/
theorem exact_externalProduct_flip_obj (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    PreservesFiniteLimits ((externalProduct X Y).flip.obj N) ∧
      PreservesFiniteColimits ((externalProduct X Y).flip.obj N) :=
  ⟨inferInstance, inferInstance⟩

/-- Maps out of `M ⊠ N` that agree on all `m ⊠ n` are equal. -/
theorem eq_of_externalPairing {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {E : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))}
    {g g' : ((externalProduct X Y).obj M).obj N ⟶ E}
    (h : ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
      g.val.app (op ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V))
          ((externalPairing X Y M N).app U V m n) =
        g'.val.app (op ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V))
          ((externalPairing X Y M N).app U V m n)) : g = g' := by
  refine (isGeneratedBy_externalPairing X Y M N).hom_ext ?_
  rintro _ ⟨⟨U, m⟩, -, ⟨V, n⟩, -, rfl⟩
  exact h U V m n

/-- The external product commutes with inverse images along maps of the two factors. -/
theorem nonempty_pullback_externalProduct_iso {X' Y' : Over (Spec (CommRingCat.of k))}
    [Smooth X'.hom] [Smooth Y'.hom] (a : X' ⟶ X) (b : Y' ⟶ Y)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Nonempty (transferPullback (prod.map a b) (((externalProduct X Y).obj M).obj N) ≅
      ((externalProduct X' Y').obj (transferPullback a M)).obj (transferPullback b N)) :=
  let ⟨θ, _⟩ := exists_pairingPullbackIso a b M N
  ⟨θ⟩

/-- The external product is associative. -/
theorem nonempty_externalProduct_associator (Z : Over (Spec (CommRingCat.of k))) [Smooth Z.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (L : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    Nonempty (transferPullback (prod.associator X Y Z).hom
        (((externalProduct X (Y ⨯ Z)).obj M).obj (((externalProduct Y Z).obj N).obj L)) ≅
      ((externalProduct (X ⨯ Y) Z).obj (((externalProduct X Y).obj M).obj N)).obj L) :=
  ⟨externalProductAssociator X Y Z M N L⟩

/-- The external product of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_externalProduct {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : isQuasicoherentDModule X M)
    (hN : isQuasicoherentDModule Y N) :
    isQuasicoherentDModule (X ⨯ Y) (((externalProduct X Y).obj M).obj N) :=
  isQuasicoherentDModule_externalProduct X Y hM hN

/-- For coherent `M`, `N` and quasi-coherent `M'`, `N'` the maps `M ⊠ N ⟶ M' ⊠ N'` are the tensor
product over `k` of the maps `M ⟶ M'` and `N ⟶ N'`, by `f ⊗ g ↦ f ⊠ g`. -/
theorem exists_linearEquiv_externalProduct_hom [QuasiCompact X.hom] [QuasiCompact Y.hom]
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : IsCoherentDModule M)
    (hN : IsCoherentDModule N) (hM' : isQuasicoherentDModule X M')
    (hN' : isQuasicoherentDModule Y N') :
    ∃ e : (M ⟶ M') ⊗[k] (N ⟶ N') ≃ₗ[k]
        (((externalProduct X Y).obj M).obj N ⟶ ((externalProduct X Y).obj M').obj N'),
      ∀ f g, e (f ⊗ₜ g) =
        ((externalProduct X Y).map f).app N ≫ ((externalProduct X Y).obj M').map g :=
  SatakeTheory.exists_linearEquiv_externalProduct_hom hM hN hM' hN'

end Values

/-- The point over `ℚ`. -/
abbrev point : Over (Spec (CommRingCat.of ℚ)) := Over.mk (𝟙 _)

instance : Smooth point.hom := inferInstanceAs (Smooth (𝟙 _))

/-- The functions on the square of the point are not zero. -/
theorem not_isZero_structureModule_point : ¬ IsZero (structureModule (point ⨯ point)) := by
  intro h
  have : Nonempty (point ⨯ point).left :=
    ⟨(prod.lift (𝟙 point) (𝟙 point) : point ⟶ point ⨯ point).left
      (show point.left from (inferInstance : Nonempty (Spec (CommRingCat.of ℚ))).some)⟩
  have : Nonempty (⊤ : (point ⨯ point).left.Opens) := ⟨⟨this.some, trivial⟩⟩
  exact one_ne_zero (α := Γ((point ⨯ point).left, ⊤))
    (congrArg (fun f : structureModule (point ⨯ point) ⟶ structureModule (point ⨯ point) =>
      f.val.app (op ⊤) (1 : Γ((point ⨯ point).left, ⊤))) (h.eq_of_src (𝟙 _) 0))

/-- The external product of the functions on the point with themselves is not zero. -/
theorem not_isZero_externalProduct_point :
    ¬ IsZero (((externalProduct point point).obj (structureModule point)).obj
      (structureModule point)) := fun h => by
  obtain ⟨e, -⟩ := exists_externalProduct_structureModule_iso point point
  exact not_isZero_structureModule_point (h.of_iso e.symm)

end LanglandsSatake.ExternalProductTests

end
