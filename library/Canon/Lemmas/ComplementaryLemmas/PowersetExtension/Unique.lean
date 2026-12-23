import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Compatibility

/-!
# Kan extensions of functors into a bicategory are unique

Two left Kan extensions of the same functor `Φ` along `F` are equivalent, and so are two right Kan
extensions. In particular they have equivalent values at every object.
-/

universe w₁ v₁ u₁ w' w'' w

open CategoryTheory Bicategory Pseudofunctor Pseudofunctor.StrongTrans

namespace ComplementaryLemmas

variable {B B' : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.{w₁, v₁} B'] {S : Type w}
  [Bicategory.{w', w''} S] {F : B ⥤ᵖ B'} {Φ : B ⥤ᵖ S}

/-- Two natural transformations out of a left Kan extension `(Ψ, η)` are isomorphic when their
restrictions along `F` become isomorphic after composition with `η`. -/
theorem IsLeftKanExtension.nonempty_iso {Ψ Ψ' : B' ⥤ᵖ S} {η : Φ ⟶ F.comp Ψ}
    (h : IsLeftKanExtension η) {α β : Ψ ⟶ Ψ'}
    (e : η ≫ α.precomp F ≅ η ≫ β.precomp F) : Nonempty (α ≅ β) :=
  haveI := h Ψ'
  ⟨((precompUnit η Ψ').core.preimageIso (X := ⟨α⟩) (Y := ⟨β⟩) (Core.isoMk e)).hom.iso⟩

/-- If natural transformations `α : Ψ → Ψ₂` and `β : Ψ₂ → Ψ` are compatible with `η : Φ → Ψ ∘ F` and
`η₂ : Φ → Ψ₂ ∘ F`, and `(Ψ, η)` is a left Kan extension, then `β ∘ α` is isomorphic to the
identity. -/
theorem IsLeftKanExtension.nonempty_iso_comp {Ψ Ψ₂ : B' ⥤ᵖ S} {η : Φ ⟶ F.comp Ψ}
    {η₂ : Φ ⟶ F.comp Ψ₂} (h : IsLeftKanExtension η) {α : Ψ ⟶ Ψ₂} {β : Ψ₂ ⟶ Ψ}
    (eα : η ≫ α.precomp F ≅ η₂) (eβ : η₂ ≫ β.precomp F ≅ η) : Nonempty (𝟙 Ψ ≅ α ≫ β) :=
  h.nonempty_iso (ρ_ η ≪≫ eβ.symm ≪≫ whiskerRightIso eα.symm (β.precomp F) ≪≫
    α_ η (α.precomp F) (β.precomp F))

/-- Two left Kan extensions `(Ψ, η)` and `(Ψ₂, η₂)` of the same functor `Φ` along `F` are
equivalent, by an equivalence that is compatible with `η` and `η₂`. -/
theorem IsLeftKanExtension.exists_equivalence {Ψ Ψ₂ : B' ⥤ᵖ S} {η : Φ ⟶ F.comp Ψ}
    {η₂ : Φ ⟶ F.comp Ψ₂} (h : IsLeftKanExtension η) (h₂ : IsLeftKanExtension η₂) :
    ∃ e : Bicategory.Equivalence Ψ Ψ₂, Nonempty (η ≫ e.hom.precomp F ≅ η₂) := by
  have := h Ψ₂
  have := h₂ Ψ
  obtain ⟨⟨α⟩, ⟨eα⟩⟩ := Functor.EssSurj.mem_essImage (precompUnit η Ψ₂).core ⟨η₂⟩
  obtain ⟨⟨β⟩, ⟨eβ⟩⟩ := Functor.EssSurj.mem_essImage (precompUnit η₂ Ψ).core ⟨η⟩
  obtain ⟨i⟩ := h.nonempty_iso_comp eα.hom.iso eβ.hom.iso
  obtain ⟨j⟩ := h₂.nonempty_iso_comp eβ.hom.iso eα.hom.iso
  exact ⟨.mkOfAdjointifyCounit i j.symm, ⟨eα.hom.iso⟩⟩

/-- The component at an object of an isomorphism of natural transformations. -/
def isoApp {Ψ Ψ' : B ⥤ᵖ S} {α β : Ψ ⟶ Ψ'} (e : α ≅ β) (b : B) : α.app b ≅ β.app b where
  hom := e.hom.as.app b
  inv := e.inv.as.app b
  hom_inv_id := congrArg (fun Γ => Γ.as.app b) e.hom_inv_id
  inv_hom_id := congrArg (fun Γ => Γ.as.app b) e.inv_hom_id

/-- Two left Kan extensions of the same functor along `F` have equivalent values at every object:
the choice of a left Kan extension is harmless. -/
theorem IsLeftKanExtension.nonempty_equivalence_obj {Ψ Ψ₂ : B' ⥤ᵖ S} {η : Φ ⟶ F.comp Ψ}
    {η₂ : Φ ⟶ F.comp Ψ₂} (h : IsLeftKanExtension η) (h₂ : IsLeftKanExtension η₂) (b : B') :
    Nonempty (Bicategory.Equivalence (Ψ.obj b) (Ψ₂.obj b)) := by
  obtain ⟨e, -⟩ := h.exists_equivalence h₂
  exact ⟨.mkOfAdjointifyCounit (isoApp e.unit b) (isoApp e.counit b)⟩

/-- Two natural transformations into a right Kan extension `(Ψ, ε)` are isomorphic when their
restrictions along `F` become isomorphic after composition with `ε`. -/
theorem nonempty_iso_of_isRightKanExtension {Ψ Ψ' : B' ⥤ᵖ S} {ε : F.comp Ψ ⟶ Φ}
    (h : IsRightKanExtension ε) {α β : Ψ' ⟶ Ψ}
    (e : α.precomp F ≫ ε ≅ β.precomp F ≫ ε) : Nonempty (α ≅ β) :=
  haveI := h Ψ'
  ⟨((precompFunctor ε Ψ').core.preimageIso (X := ⟨α⟩) (Y := ⟨β⟩) (Core.isoMk e)).hom.iso⟩

/-- If natural transformations `α : Ψ → Ψ₂` and `β : Ψ₂ → Ψ` are compatible with `ε : Ψ ∘ F → Φ` and
`ε₂ : Ψ₂ ∘ F → Φ`, and `(Ψ, ε)` is a right Kan extension, then `β ∘ α` is isomorphic to the
identity. -/
theorem nonempty_iso_comp_of_isRightKanExtension {Ψ Ψ₂ : B' ⥤ᵖ S} {ε : F.comp Ψ ⟶ Φ}
    {ε₂ : F.comp Ψ₂ ⟶ Φ} (h : IsRightKanExtension ε) {α : Ψ ⟶ Ψ₂} {β : Ψ₂ ⟶ Ψ}
    (eα : α.precomp F ≫ ε₂ ≅ ε) (eβ : β.precomp F ≫ ε ≅ ε₂) : Nonempty (𝟙 Ψ ≅ α ≫ β) :=
  nonempty_iso_of_isRightKanExtension h (λ_ ε ≪≫ eα.symm ≪≫
    whiskerLeftIso (α.precomp F) eβ.symm ≪≫ (α_ (α.precomp F) (β.precomp F) ε).symm)

/-- Two right Kan extensions `(Ψ, ε)` and `(Ψ₂, ε₂)` of the same functor `Φ` along `F` are
equivalent, by an equivalence that is compatible with `ε` and `ε₂`. -/
theorem exists_equivalence_of_isRightKanExtension {Ψ Ψ₂ : B' ⥤ᵖ S} {ε : F.comp Ψ ⟶ Φ}
    {ε₂ : F.comp Ψ₂ ⟶ Φ} (h : IsRightKanExtension ε) (h₂ : IsRightKanExtension ε₂) :
    ∃ e : Bicategory.Equivalence Ψ Ψ₂, Nonempty (e.hom.precomp F ≫ ε₂ ≅ ε) := by
  have := h Ψ₂
  have := h₂ Ψ
  obtain ⟨⟨α⟩, ⟨eα⟩⟩ := Functor.EssSurj.mem_essImage (precompFunctor ε₂ Ψ).core ⟨ε⟩
  obtain ⟨⟨β⟩, ⟨eβ⟩⟩ := Functor.EssSurj.mem_essImage (precompFunctor ε Ψ₂).core ⟨ε₂⟩
  obtain ⟨i⟩ := nonempty_iso_comp_of_isRightKanExtension h eα.hom.iso eβ.hom.iso
  obtain ⟨j⟩ := nonempty_iso_comp_of_isRightKanExtension h₂ eβ.hom.iso eα.hom.iso
  exact ⟨.mkOfAdjointifyCounit i j.symm, ⟨eα.hom.iso⟩⟩

/-- Two right Kan extensions of the same functor along `F` have equivalent values at every object:
the choice of a right Kan extension is harmless. -/
theorem nonempty_equivalence_obj_of_isRightKanExtension {Ψ Ψ₂ : B' ⥤ᵖ S} {ε : F.comp Ψ ⟶ Φ}
    {ε₂ : F.comp Ψ₂ ⟶ Φ} (h : IsRightKanExtension ε) (h₂ : IsRightKanExtension ε₂) (b : B') :
    Nonempty (Bicategory.Equivalence (Ψ.obj b) (Ψ₂.obj b)) := by
  obtain ⟨e, -⟩ := exists_equivalence_of_isRightKanExtension h h₂
  exact ⟨.mkOfAdjointifyCounit (isoApp e.unit b) (isoApp e.counit b)⟩

end ComplementaryLemmas
