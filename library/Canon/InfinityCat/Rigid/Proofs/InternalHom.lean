import Canon.InfinityCat.Rigid.Proofs.Criterion
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence

/-!
# Internal Homs out of compact objects of rigid categories

Let `A` be rigid and compactly generated, with points of its compact objects.  Exterior products
of compact objects are compact, and multiplication, whose right adjoint preserves small colimits,
keeps them compact.  So tensor products of compact objects are compact, and tensoring with a
compact object has a right adjoint that preserves small colimits.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, Lemma 9.1.5.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.nonempty_iso_multiplication_exterior`: the
  multiplication sends exterior products to tensor products.
* `InfinityCat.SymmetricMonoidalInfinityCategory.isCardinalCompact_tensor_of_multiplication`:
  tensor products of compact objects are compact.
* `InfinityCat.SymmetricMonoidalInfinityCategory.exists_adjunction_tensor`: the internal Hom.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

namespace SymmetricMonoidalInfinityCategory

open Operators

variable {A B : SymmetricMonoidalInfinityCategory.{u}}

/-- The multiplication restricts along the two inclusions to the identity. -/
theorem areNaturallyEquivalent_multiplication_inclusion {i : Fin 2 → (A.total ⟶ B.total)}
    {m : B.total ⟶ A.total} (hm : A.IsMultiplication.{w} i m)
    (hi : ∀ k, i k ≫ B.proj = A.proj) (hmp : m ≫ A.proj = B.proj) (k : Fin 2) :
    AreNaturallyEquivalent (underlyingMap (i k) (hi k) ≫ underlyingMap m hmp)
      (𝟙 (underlying A.proj : SSet.{u})) := by
  obtain ⟨-, -, -, he⟩ := hm
  have hc : underlyingMap (p := A.proj) (q := A.proj) (i k ≫ m)
      (by rw [Category.assoc, hmp, hi k]) = underlyingMap (i k) (hi k) ≫ underlyingMap m hmp := by
    rw [← cancel_mono (underlying A.proj).ι]
    simp only [Category.assoc, underlyingMap_ι]
    rw [← Category.assoc (underlyingMap (i k) (hi k)), underlyingMap_ι, Category.assoc]
  have hid : underlyingMap (p := A.proj) (q := A.proj) (𝟙 A.total) (Category.id_comp _) =
      𝟙 _ := by
    rw [← cancel_mono (underlying A.proj).ι, underlyingMap_ι, Category.comp_id, Category.id_comp]
  have h := AreNaturallyEquivalentOver.underlyingMap (hG := by rw [Category.assoc, hmp, hi k])
    (hG' := Category.id_comp _) (he k)
  rwa [hc, hid] at h

/-- The multiplication restricts along the two inclusions to the identity, on objects. -/
theorem nonempty_iso_multiplication_inclusion {i : Fin 2 → (A.total ⟶ B.total)}
    {m : B.total ⟶ A.total} (hm : A.IsMultiplication.{w} i m)
    (hi : ∀ k, i k ≫ B.proj = A.proj) (hmp : m ≫ A.proj = B.proj) (k : Fin 2)
    (x : (underlying A.proj : SSet.{u}) _⦋0⦌) :
    Nonempty (objColour (C := A) ((underlyingMap m hmp).app _
      ((underlyingMap (i k) (hi k)).app _ x)) ≅ objColour x) := by
  obtain ⟨η, h₀, h₁, hη⟩ := areNaturallyEquivalent_multiplication_inclusion hm hi hmp k
  let e := MapEdge.component η h₀ h₁ x
  have hh := (isInvertibleEdge_iff_isIso_class (X := (underlyingQCat A).obj) e).1
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := e) rfl (hη x))
  exact ⟨(underlyingToColours A).mapIso
    (@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk e.toTruncated) hh)⟩

/-- Multiplication sends an exterior product to the tensor product. -/
theorem nonempty_iso_multiplication_exterior {i : Fin 2 → (A.total ⟶ B.total)}
    {m : B.total ⟶ A.total} (hm : A.IsMultiplication.{w} i m)
    (hmf : IsSymmetricMonoidalFunctor B A m) (hi : ∀ k, IsSymMonFunctor A.proj B.proj (i k))
    {TB : (underlying B.proj : SSet.{u}) ⊗ (underlying B.proj : SSet.{u}) ⟶
      (underlying B.proj : SSet.{u})} (hTB : B.IsTensorProduct TB)
    (x y : (underlying A.proj : SSet.{u}) _⦋0⦌) :
    Nonempty (objColour (C := A) ((underlyingFunctor hmf).hom.app _
      (((underlyingMap (i 0) (hi 0).1 ⊗ₘ underlyingMap (i 1) (hi 1).1) ≫ TB).app _ (x, y))) ≅
      objColour x ⊗ objColour y) := by
  let u₀ := underlyingMap (i 0) (hi 0).1
  let u₁ := underlyingMap (i 1) (hi 1).1
  have e₁ : ((u₀ ⊗ₘ u₁) ≫ TB).app _ (x, y) =
      (lift (SSet.const (u₀.app _ x)) u₁ ≫ TB).app _ y :=
    congrArg (fun t => TB.app (op ⦋0⦌) (t, u₁.app _ y))
      (SSet.const_app_vertex (u₀.app _ x) y).symm
  obtain ⟨p⟩ := nonempty_tensor_objColour_iso hTB (SSet.const (u₀.app _ x)) u₁ y
  obtain ⟨j₀⟩ := nonempty_iso_multiplication_inclusion hm (fun k => (hi k).1) hmf.1 0 x
  obtain ⟨j₁⟩ := nonempty_iso_multiplication_inclusion hm (fun k => (hi k).1) hmf.1 1 y
  let Φ := colourFunctor (isOperatorCategory_homotopyIndex B) (isOperatorCategory_homotopyIndex A)
    (ofSymMon hmf)
  let c₀ : ∀ z, Φ.obj (objColour z) ≅ objColour ((underlyingFunctor hmf).hom.app _ z) :=
    fun z => (underlyingToColoursIso hmf).app (Truncated.HomotopyCategory.mk z)
  exact ⟨((j₀.symm ⊗ᵢ j₁.symm) ≪≫ ((c₀ _).symm ⊗ᵢ (c₀ _).symm) ≪≫
    Functor.Monoidal.μIso Φ _ _ ≪≫
    Φ.mapIso ((eqToIso (congrArg objColour (SSet.const_app_vertex (u₀.app _ x) y).symm) ⊗ᵢ
      Iso.refl _) ≪≫ p ≪≫ eqToIso (congrArg objColour e₁.symm)) ≪≫ c₀ _).symm⟩

/-- Tensor products of compact objects are compact, when exterior products of compact objects
are and the right adjoint of multiplication preserves small colimits. -/
theorem isCardinalCompact_tensor_of_multiplication {i : Fin 2 → (A.total ⟶ B.total)}
    {m : B.total ⟶ A.total} (hm : A.IsMultiplication.{w} i m)
    (hmf : IsSymmetricMonoidalFunctor B A m) {R : underlyingQCat A ⟶ underlyingQCat B}
    (adj : Adjunction (underlyingFunctor hmf) R) (hR : SSet.PreservesSmallColimits.{w} R.hom)
    {U : SSet.QCat.{u}} {S : U.obj _⦋0⦌}
    {a : TwoCells.timesQCat U (underlyingQCat A) ⟶ underlyingQCat A}
    (ha : IsStableTensorProduct.{w} (C := U.obj) (D := (underlyingQCat A).obj) a.hom)
    (hS : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 (underlyingQCat A).obj) ≫ a.hom)
      (𝟙 (underlyingQCat A).obj))
    (hpoint : ∀ c : (underlyingQCat A).obj _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀ c →
      ∃ (F : U ⟶ underlyingQCat A) (G : underlyingQCat A ⟶ U),
        Nonempty (Adjunction F G) ∧ SSet.PreservesSmallColimits.{w} F.hom ∧
        SSet.PreservesSmallColimits.{w} G.hom ∧
        ∃ e : Edge (F.hom.app _ S) c, IsInvertibleEdge e)
    {T : (underlying A.proj : SSet.{u}) ⊗ (underlying A.proj : SSet.{u}) ⟶
      (underlying A.proj : SSet.{u})} (hT : A.IsTensorProduct T)
    {x y : (underlying A.proj : SSet.{u}) _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} ℵ₀ x) (hy : SSet.IsCardinalCompact.{w} ℵ₀ y) :
    SSet.IsCardinalCompact.{w} ℵ₀ ((lift (SSet.const x) (𝟙 _) ≫ T).app _ y) := by
  obtain ⟨⟨-, hi, TB, hTB, hP⟩, -, -, -⟩ := id hm
  have hc := isCardinalCompact_exterior_of_points (T := underlyingQCat B) ha hS hpoint hP x y hx hy
  have hMc := adj.isCardinalCompact_app (fun K hK p c _ hc => hR K hK p c hc) hc
  obtain ⟨q⟩ := nonempty_tensor_objColour_iso hT (SSet.const x) (𝟙 _) y
  obtain ⟨j⟩ := nonempty_iso_multiplication_exterior hm hmf hi hTB x y
  let I : objColour (C := A) ((lift (SSet.const x) (𝟙 _) ≫ T).app _ y) ≅
      objColour ((underlyingFunctor hmf).hom.app _
        (((underlyingMap (i 0) (hi 0).1 ⊗ₘ underlyingMap (i 1) (hi 1).1) ≫ TB).app _ (x, y))) :=
    q.symm ≪≫ (eqToIso (congrArg objColour (SSet.const_app_vertex x y)) ⊗ᵢ Iso.refl _) ≪≫ j.symm
  exact isCardinalCompact_of_retract ((underlyingToColours A).preimageIso I).retract hMc

/-- Tensoring with a compact object has a right adjoint that preserves small colimits. -/
theorem exists_adjunction_tensor (hA : A.IsPresentablyStableSymmetricMonoidal.{w})
    (hgen : IsCompactlyGenerated.{w} (underlying A.proj : SSet.{u}))
    {i : Fin 2 → (A.total ⟶ B.total)} {m : B.total ⟶ A.total} (hm : A.IsMultiplication.{w} i m)
    (hmf : IsSymmetricMonoidalFunctor B A m) {R : underlyingQCat A ⟶ underlyingQCat B}
    (adj : Adjunction (underlyingFunctor hmf) R) (hR : SSet.PreservesSmallColimits.{w} R.hom)
    {U : SSet.QCat.{u}} {S : U.obj _⦋0⦌}
    {a : TwoCells.timesQCat U (underlyingQCat A) ⟶ underlyingQCat A}
    (ha : IsStableTensorProduct.{w} (C := U.obj) (D := (underlyingQCat A).obj) a.hom)
    (hS : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 (underlyingQCat A).obj) ≫ a.hom)
      (𝟙 (underlyingQCat A).obj))
    (hpoint : ∀ c : (underlyingQCat A).obj _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀ c →
      ∃ (F : U ⟶ underlyingQCat A) (G : underlyingQCat A ⟶ U),
        Nonempty (Adjunction F G) ∧ SSet.PreservesSmallColimits.{w} F.hom ∧
        SSet.PreservesSmallColimits.{w} G.hom ∧
        ∃ e : Edge (F.hom.app _ S) c, IsInvertibleEdge e)
    {T : (underlying A.proj : SSet.{u}) ⊗ (underlying A.proj : SSet.{u}) ⟶
      (underlying A.proj : SSet.{u})} (hT : A.IsTensorProduct T)
    {x : (underlying A.proj : SSet.{u}) _⦋0⦌} (hx : SSet.IsCardinalCompact.{w} ℵ₀ x) :
    ∃ G : underlyingQCat A ⟶ underlyingQCat A,
      Nonempty (Adjunction (ObjectProperty.homMk (lift (SSet.const x) (𝟙 _) ≫ T) :
        underlyingQCat A ⟶ underlyingQCat A) G) ∧ SSet.PreservesSmallColimits.{w} G.hom := by
  obtain ⟨⟨_, hAp⟩, hAs⟩ := And.intro hA.1.1 hA.2
  let F : underlyingQCat A ⟶ underlyingQCat A :=
    ObjectProperty.homMk (lift (SSet.const x) (𝟙 _) ≫ T)
  obtain ⟨G₀, hG₀⟩ := (InfinityFoundations.adjointFunctorTheorem_proved.1 _ _ hAp hAp
    F.hom).1.2 ((hA.1.2 T hT).2 x)
  obtain ⟨adjG⟩ :=
    IsLeftAdjoint.nonempty_adjunction (F := F) (G := ObjectProperty.homMk G₀) hG₀
  obtain ⟨S', hS', hSc, hSgen⟩ := hgen.exists_generators
  exact ⟨_, ⟨adjG⟩, adjG.preservesSmallColimits_of_detectsInvertible (S := S') hAs hAs
    hAp.1 hAp.1 hAp.2.1 hAp.2.1 hSc
    (fun s hs => isCardinalCompact_tensor_of_multiplication hm hmf adj hR ha hS hpoint hT hx
      (hSc s hs))
    (DetectsInvertible.of_smallColimitClosure hSgen) S' hSc
    (DetectsInvertible.of_smallColimitClosure hSgen)⟩

end SymmetricMonoidalInfinityCategory

end InfinityCat
