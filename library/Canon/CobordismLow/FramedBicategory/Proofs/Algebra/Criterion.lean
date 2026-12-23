import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Reduction.Free

/-!
# Equivalences out of a presented bicategory with duals and adjoints

A homomorphism out of a presented bicategory with duals and right adjoints is an equivalence once
it reaches every object, reaches the 1-morphisms from the unit to a representing family of objects
and is bijective on the 2-morphisms from the identity of the unit to a representing family of
endomorphisms of the unit. A weakly invertible last factor can be cancelled from a composite with
a right adjoint.

## Main results

* `CobordismLow.isLeftAdjoint_of_comp_right`: the cancellation.
* `CobordismLow.isEquivalence_of_representatives`: the criterion.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon SymmetricMonoidalBicategoryData

universe w v t w' v' t' u

section LeftAdjoints

variable {B : Type t} [Bicategory.{w, v} B] {a b c : B}

/-- A weakly invertible 1-morphism has a right adjoint. -/
theorem isLeftAdjoint_of_weakInverse {f : a ⟶ b} {f' : b ⟶ a} (i : WeakInverse f f') :
    IsLeftAdjoint f :=
  IsLeftAdjoint.mk (Canon.Equivalence.homAdjunction
    (Bicategory.Equivalence.mkOfAdjointifyCounit i.unit i.counit))

/-- Having a right adjoint is invariant under isomorphism. -/
theorem isLeftAdjoint_of_iso {f g : a ⟶ b} (e : f ≅ g) (hf : IsLeftAdjoint f) :
    IsLeftAdjoint g := by
  obtain ⟨⟨r⟩⟩ := hf
  exact IsLeftAdjoint.mk (BicatAdjunction.ofIsoLeft r.adj e)

/-- A composite of 1-morphisms with right adjoints has one. -/
theorem isLeftAdjoint_comp {f : a ⟶ b} {g : b ⟶ c} (hf : IsLeftAdjoint f) (hg : IsLeftAdjoint g) :
    IsLeftAdjoint (f ≫ g) := by
  obtain ⟨⟨r⟩⟩ := hf
  obtain ⟨⟨s⟩⟩ := hg
  exact IsLeftAdjoint.mk (r.adj.comp s.adj)

/-- A weakly invertible last factor can be cancelled from a 1-morphism with a right adjoint. -/
theorem isLeftAdjoint_of_comp_right {g : b ⟶ c} {g' : c ⟶ b} (i : WeakInverse g g') {f : a ⟶ b}
    (h : IsLeftAdjoint (f ≫ g)) : IsLeftAdjoint f :=
  isLeftAdjoint_of_iso (α_ _ _ _ ≪≫ whiskerLeftIso f i.unit.symm ≪≫ ρ_ f)
    (isLeftAdjoint_comp h (isLeftAdjoint_of_weakInverse i.symm))

end LeftAdjoints

section Representatives

variable {B : Type t'} [Bicategory.{w', v'} B] {C : Type t} [Bicategory.{w, v} C] (F : B ⥤ᵖ C)

/-- Bijectivity of a pseudofunctor on the 2-morphisms between two 1-morphisms is invariant under
isomorphism of the target. -/
theorem bijective_map₂_of_iso {a b : B}
    {g f f' : a ⟶ b} (e : f ≅ f') (h : Function.Bijective (F.map₂ : (g ⟶ f') → _)) :
    Function.Bijective (F.map₂ : (g ⟶ f) → _) := by
  let p : (g ⟶ f) ≃ (g ⟶ f') := (Iso.refl g).homCongr e
  let q : (F.map g ⟶ F.map f) ≃ (F.map g ⟶ F.map f') :=
    (Iso.refl (F.map g)).homCongr (F.map₂Iso e)
  have key : (F.map₂ : (g ⟶ f) → _) = q.symm ∘ F.map₂ ∘ p := by
    funext η
    simp [p, q]
  rw [key]
  exact q.symm.bijective.comp (h.comp p.bijective)

/-- A pseudofunctor reaches the 1-morphisms to the image of an object if it reaches those to the
image of an equivalent object. -/
theorem exists_map_iso_of_equivalent {o a a' : B}
    (e : AreEquivalentObjects a a')
    (h : ∀ k : F.obj o ⟶ F.obj a', ∃ g, Nonempty (F.map g ≅ k)) (k : F.obj o ⟶ F.obj a) :
    ∃ g, Nonempty (F.map g ≅ k) := by
  obtain ⟨f, f', ⟨η⟩, -⟩ := e
  obtain ⟨g, ⟨θ⟩⟩ := h (k ≫ F.map f)
  exact ⟨g ≫ f', ⟨F.mapComp g f' ≪≫ whiskerRightIso θ _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso k ((F.mapComp f f').symm ≪≫ F.map₂Iso η.symm ≪≫ F.mapId a) ≪≫ ρ_ k⟩⟩

end Representatives

section Criterion

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type t} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C]

/-- A homomorphism out of a presented bicategory whose generating objects have duals and whose
generating 1-morphisms have right adjoints is an equivalence if it reaches every object, reaches
the 1-morphisms from the unit to a family of objects representing all up to equivalence, and is
bijective on the 2-morphisms from the identity of the unit to a family representing its
endomorphisms up to isomorphism. -/
theorem isEquivalence_of_representatives (H : SymmetricMonoidalHomomorphism P.Free C)
    (hdual : ∀ x : P.Obj, Nonempty (DualData (SymmetricMonoidalPresentation.Free.mk (P := P)
      (.of x))))
    (hadj : ∀ {a b : SymmetricMonoidalComputad.Word P.Obj} (f : P.Hom a b),
      IsLeftAdjoint (SymmetricMonoidalPresentation.Free.ofHom (P := P) f))
    (hobj : ∀ c : C, ∃ a : P.Free, AreEquivalentObjects (H.obj a) c)
    {ι : Sort*} (w : ι → P.Free) (hw : ∀ a, ∃ i, AreEquivalentObjects a (w i))
    (hhom : ∀ (i : ι) (k : H.obj unit ⟶ H.obj (w i)), ∃ g, Nonempty (H.map g ≅ k))
    {κ : Sort*} (x : κ → ((unit : P.Free) ⟶ unit)) (hx : ∀ y, ∃ j, Nonempty (y ≅ x j))
    (hend : ∀ j, Function.Bijective (H.map₂ : (𝟙 (unit : P.Free) ⟶ x j) → _)) :
    H.IsEquivalence :=
  SymmetricMonoidalPresentation.Free.isEquivalence_of_dual H hdual hadj hobj
    (fun a k => let ⟨i, e⟩ := hw a
      exists_map_iso_of_equivalent H.toPseudofunctor e (hhom i) k)
    (fun y => let ⟨j, ⟨e⟩⟩ := hx y
      bijective_map₂_of_iso H.toPseudofunctor e (hend j))

end Criterion

end CobordismLow
