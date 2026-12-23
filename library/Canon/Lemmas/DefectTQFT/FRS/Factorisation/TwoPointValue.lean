/-
The value of the two-point drawing on the disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BoundaryPairing
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.Modular

/-!
# The value of the two-point drawing on the disc

A loop labelled `M` and `N`, rising through the fields `ψ : M ⊗ U ⟶ N` and `ψ' : N ⊗ U' ⟶ M`,
with the `U`-line from below and the `U'`-line from above, is a morphism `U ⟶ U'ᘁ`: a bend of `ψ`
followed by one of `ψ'`.  Between simple objects it is a multiple of any isomorphism, and the
multiple is a perfect pairing of the fields.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.discComposite`: the morphism.
* `DefectTQFT.FrobeniusNetwork.discPairing`: the bilinear form of its multiples.

## Main results

* `DefectTQFT.FrobeniusNetwork.discComposite_eq`: the multiple.
* `DefectTQFT.FrobeniusNetwork.isPerfPair_discPairing`: the form is perfect.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj CategoryTheory.Semisimple
open scoped ModObj

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

variable (k) in
/-- The loop through two morphisms, with the line of `U` from below and that of `U'` from above. -/
def discComposite (M N U U' : C) : (M ⊗ U ⟶ N) →ₗ[k] (N ⊗ U' ⟶ M) →ₗ[k] (U ⟶ (U'ᘁ : C)) :=
  (Linear.comp U ((Mᘁ : C) ⊗ N) (U'ᘁ : C)).compl₁₂ (lowerBend k θ N M U).toLinearMap
    (upperBend k N M U').toLinearMap

theorem discComposite_apply (M N U U' : C) (ψ : M ⊗ U ⟶ N) (ψ' : N ⊗ U' ⟶ M) :
    discComposite k θ M N U U' ψ ψ' = lowerBend k θ N M U ψ ≫ upperBend k N M U' ψ' :=
  rfl

variable [IsAlgClosed k] [TensorCat.IsLocallyFinite k C] {A : C} [FrobeniusObj A]

/-- The endomorphisms of a simple object as scalars. -/
def simpleScalar (U : C) [Simple U] : (U ⟶ U) ≃ₗ[k] k :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (U ⟶ U) (𝟙 U))
    ⟨smul_left_injective k (id_nonzero U), fun f =>
      (FSymbol.exists_eq_smul_id_of_simple U f).imp fun _ h => h.symm⟩).symm

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] in
theorem simpleScalar_smul_id (U : C) [Simple U] (f : U ⟶ U) :
    simpleScalar (k := k) U f • 𝟙 U = f :=
  (simpleScalar (k := k) U).symm_apply_apply f

variable {θ} {M N : Mod C A} {U U' : C} [Simple U] (e : U ≅ (U'ᘁ : C))

variable (k θ M N) in
/-- The multiples of `e` which the loops through two boundary fields are. -/
def discPairing : boundaryFields k M N U →ₗ[k] boundaryFields k N M U' →ₗ[k] k :=
  ((discComposite k θ M.X N.X U U').compl₁₂ (Submodule.subtype _) (Submodule.subtype _)).compr₂
    ((simpleScalar U).toLinearMap.comp (Linear.rightComp k U e.inv))

/-- The loop through boundary fields is their multiple of the isomorphism. -/
theorem discComposite_eq (ψ : boundaryFields k M N U) (ψ' : boundaryFields k N M U') :
    discComposite k θ M.X N.X U U' ψ.1 ψ'.1 = discPairing k θ M N e ψ ψ' • e.hom := by
  rw [← cancel_mono e.inv, Linear.smul_comp, e.hom_inv_id]
  exact (simpleScalar_smul_id U _).symm

/-- The loop as a multiple of the identity of `U`. -/
theorem bends_comp_eq (ψ : boundaryFields k M N U) (ψ' : boundaryFields k N M U') :
    lowerBend k θ N.X M.X U ψ.1 ≫ upperBend k N.X M.X U' ψ'.1 ≫ e.inv =
      discPairing k θ M N e ψ ψ' • 𝟙 U := by
  rw [← Category.assoc, ← discComposite_apply, discComposite_eq e, Linear.smul_comp,
    e.hom_inv_id]

variable [TensorCat.IsSemisimple C] (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A)
  (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)

include hA hμΔ in
/-- **The pairing of boundary fields on the disc is perfect.** -/
theorem isPerfPair_discPairing : (discPairing k θ M N e).IsPerfPair := by
  classical
  let X : TensorCat.SimpleClass C → C :=
    fun s => if Nonempty (U ≅ s.out) then U else s.out
  have hX : ∀ s, Nonempty (X s ≅ s.out) := fun s => by
    by_cases h : Nonempty (U ≅ s.out)
    · simp only [X, if_pos h]
      exact h
    · simp only [X, if_neg h]
      exact ⟨Iso.refl _⟩
  have hsimple : ∀ s, Simple (X s) := fun s => Simple.of_iso (hX s).some
  have o : HomOrthogonal X :=
    FSymbol.homOrthogonal_of_simple (k := k) X hsimple fun s t h => by
      obtain ⟨a⟩ := h
      exact TensorCat.SimpleClass.eq_of_nonempty_out_iso
        ⟨(hX s).some.symm ≪≫ a ≪≫ (hX t).some⟩
  obtain ⟨s, ⟨hs⟩⟩ : ∃ s : TensorCat.SimpleClass C, Nonempty (U ≅ s.out) :=
    TensorCat.SimpleClass.exists_nonempty_iso_out U inferInstance
  have hsU : X s = U := if_pos ⟨hs⟩
  obtain ⟨D⟩ := FSymbol.nonempty_decomposition_of_simple (k := k) X (fun Z hZ => by
    obtain ⟨t, ⟨a⟩⟩ := TensorCat.SimpleClass.exists_nonempty_iso_out Z hZ
    exact ⟨t, ⟨a ≪≫ (hX t).some.symm⟩⟩) ((M.Xᘁ : C) ⊗ N.X)
  have := TensorCat.IsLocallyFinite.finite_hom (k := k) (N.X ⊗ U') M.X
  have key : ∀ {V : C} (eV : V = U)
      (Q : boundaryFields k N M U' →ₗ[k] boundaryFields k M N V →ₗ[k] k) (κ : (U'ᘁ : C) ≅ V),
      (∀ ψ ψ', lowerBend k θ N.X M.X V ψ.1 ≫ upperBend k N.X M.X U' ψ'.1 ≫ κ.hom =
        (1 * Q ψ' ψ) • 𝟙 V) → X s = V → Q.IsPerfPair := by
    intro V eV Q κ hQ hV
    subst hV
    exact isPerfPair_of_bends hA hμΔ (M := N) (N := M) D o
      (fun t f => have := hsimple t; FSymbol.exists_eq_smul_id_of_simple (X t) f)
      (have := hsimple s; id_nonzero (X s)) κ Q fun ψ' ψ => hQ ψ ψ'
  exact (key rfl (discPairing k θ M N e).flip e.symm
    (fun ψ ψ' => by rw [_root_.one_mul]; exact bends_comp_eq e ψ ψ') hsU).flip

end DefectTQFT.FrobeniusNetwork

end
