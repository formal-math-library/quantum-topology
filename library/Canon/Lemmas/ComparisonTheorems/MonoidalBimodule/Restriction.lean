/-
Braided functors from a Deligne tensor product to a Drinfeld centre and their restrictions to the
two factors.
-/
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.CentreFunctors
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.Sections
import Canon.TensorCat.Centralizer

/-!
# Braided functors from a Deligne tensor product to a Drinfeld centre

Let `K : A × B ⥤ E`, `(a, b) ↦ a ⊠ b`, exhibit the braided category `E` as the Deligne tensor
product of the braided categories `A` and `B`, and let `P` be an abelian monoidal category whose
tensor product is right exact and linear in each variable. Braided functors `Φ` from `E` to the
Drinfeld centre of `P`, right exact and linear as functors to `P`, are the same as pairs of such
functors `T` from `A` and `S` from `B` whose values centralise each other.

* `exists_braided_extension`: every pair comes from a functor `Φ` with `Φ (a ⊠ b) ≅ T a ⊗ S b`.
  It restricts to `T` and `S` by `exists_section_isos`.
* `existsUnique_iso_of_restrictions`: monoidal isomorphisms between the restrictions of two functors
  come from a unique monoidal isomorphism of the functors.
-/

noncomputable section

namespace ComparisonTheorems.MonoidalBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]

/-- The functor `(a, b) ↦ T a ⊗ S b` is right exact and linear in each variable. -/
theorem isRightExactBilinear_prod_tensor {T : A ⥤ DrinfeldCenter P} {S : B ⥤ DrinfeldCenter P}
    (hP : IsRightExactBilinear k (curriedTensor P))
    (hT : IsRightExactLinear k (T ⋙ DrinfeldCenter.forget P))
    (hS : IsRightExactLinear k (S ⋙ DrinfeldCenter.forget P)) :
    IsRightExactBilinear k
      (Functor.curry.obj ((T.prod S ⋙ tensor (DrinfeldCenter P)) ⋙ DrinfeldCenter.forget P)) := by
  refine ⟨fun a => IsRightExactLinear.of_iso (F := (S ⋙ DrinfeldCenter.forget P) ⋙
      tensorLeft ((DrinfeldCenter.forget P).obj (T.obj a)))
    (NatIso.ofComponents (fun _ => Iso.refl _) fun {b b'} g => ?_) (hS.comp (hP.1 _)),
    fun b => IsRightExactLinear.of_iso (F := (T ⋙ DrinfeldCenter.forget P) ⋙
      tensorRight ((DrinfeldCenter.forget P).obj (S.obj b)))
    (NatIso.ofComponents (fun _ => Iso.refl _) fun {a a'} f => ?_) (hT.comp (hP.2 _))⟩
  · have h : (DrinfeldCenter.forget P).map (T.obj a ◁ S.map g) =
        (DrinfeldCenter.forget P).map (T.map (𝟙 a) ⊗ₘ S.map g) := by
      rw [T.map_id, id_tensorHom]
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)
  · have h : (DrinfeldCenter.forget P).map (T.map f ▷ S.obj b) =
        (DrinfeldCenter.forget P).map (T.map f ⊗ₘ S.map (𝟙 b)) := by
      rw [S.map_id, tensorHom_id]
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

variable [MonoidalCategory A] [BraidedCategory A] [MonoidalCategory B] [BraidedCategory B]
  [BraidedCategory E] {K : A × B ⥤ E} [K.Monoidal]
  (hK : IsDeligneTensorProduct k (Functor.curry.obj K)) (bK : IsProdBraided K)
  (hE : IsRightExactBilinear k (curriedTensor E))
  (hL : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
  (hP : IsRightExactBilinear k (curriedTensor P))

include hK bK hE hL hP

/-- Two braided functors `T` and `S` to a Drinfeld centre, right exact and linear, whose values
centralise each other, give a braided functor on the Deligne tensor product with the value
`T a ⊗ S b` at `a ⊠ b`. -/
theorem exists_braided_extension {T : A ⥤ DrinfeldCenter P} {S : B ⥤ DrinfeldCenter P} [T.Braided]
    [S.Braided] (hT : IsRightExactLinear k (T ⋙ DrinfeldCenter.forget P))
    (hS : IsRightExactLinear k (S ⋙ DrinfeldCenter.forget P))
    (hc : ∀ a b, Centralize (T.obj a) (S.obj b)) :
    ∃ (Φ : E ⥤ DrinfeldCenter P) (_ : Φ.Braided)
      (i : K ⋙ Φ ≅ T.prod S ⋙ tensor (DrinfeldCenter P)),
      IsRightExactLinear k (Φ ⋙ DrinfeldCenter.forget P) ∧ NatTrans.IsMonoidal i.hom := by
  obtain ⟨Φ, hm, i, hΦ, hi⟩ := exists_monoidal_extension hK hL hP hE
    (T.prod S ⋙ tensor (DrinfeldCenter P)) (isRightExactBilinear_prod_tensor hP hT hS)
  have h : IsProdBraided (K ⋙ Φ) :=
    isProdBraided_of_iso i hi ((prod_comp_tensor_braiding_iff T S).2 hc)
  exact ⟨Φ, { hm with braided := braided_of_pairs hK hE hL hP bK hΦ h }, i, hΦ, hi⟩

/-- Monoidal isomorphisms between the restrictions to the two factors of two braided functors on a
Deligne tensor product come from a unique monoidal isomorphism of the functors. -/
theorem existsUnique_iso_of_restrictions {Φ Φ' : E ⥤ DrinfeldCenter P} [Φ.Braided] [Φ'.Braided]
    (hΦ : IsRightExactLinear k (Φ ⋙ DrinfeldCenter.forget P))
    (hΦ' : IsRightExactLinear k (Φ' ⋙ DrinfeldCenter.forget P))
    (a : Prod.sectL A (𝟙_ B) ⋙ K ⋙ Φ ≅ Prod.sectL A (𝟙_ B) ⋙ K ⋙ Φ')
    (ha : NatTrans.IsMonoidal a.hom)
    (b : Prod.sectR (𝟙_ A) B ⋙ K ⋙ Φ ≅ Prod.sectR (𝟙_ A) B ⋙ K ⋙ Φ')
    (hb : NatTrans.IsMonoidal b.hom) :
    ∃! α : Φ ≅ Φ', NatTrans.IsMonoidal α.hom ∧
      (∀ x : A, α.hom.app (K.obj (x, 𝟙_ B)) = a.hom.app x) ∧
      ∀ y : B, α.hom.app (K.obj (𝟙_ A, y)) = b.hom.app y := by
  obtain ⟨ψ, hψ, hψa, hψb⟩ := exists_natIso_of_sections (comp_braided_braiding K Φ bK)
    (comp_braided_braiding K Φ' bK) a ha b hb
  obtain ⟨α, hα, hu⟩ := existsUnique_natIso_centre hK hL hΦ hΦ' hP ψ
  have h : Functor.whiskerLeft K α.hom = ψ.hom := congrArg Iso.hom hα
  refine ⟨α, ⟨isMonoidal_of_pairs hK hE hL hP hΦ hΦ' α.hom (h ▸ hψ),
    fun x => (congrArg (fun t => NatTrans.app t _) h).trans (hψa x),
    fun y => (congrArg (fun t => NatTrans.app t _) h).trans (hψb y)⟩, ?_⟩
  rintro α' ⟨hα', ha', hb'⟩
  have h' : Functor.whiskerLeft K α'.hom = ψ.hom := natTrans_ext_of_sections
    (fun x => (ha' x).trans (hψa x).symm) (fun y => (hb' y).trans (hψb y).symm)
  exact hu α' (Iso.ext h')

end ComparisonTheorems.MonoidalBimodule

end
