import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.SectionPoint

/-!
# Functions at points of an affine open set

A ring map `j` from the functions on an affine open set `U` gives a point of `U`.  Its graph takes
the function `r ⊗ a` on `Spec S × U` to `r * j a`.

## Main results

* `ClassicalLanglands.Picard.appLE_graph_productMap`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open ClassicalLanglands.CurveBridge
open CartesianMonoidalCategory (fst snd)
open scoped TensorProduct

noncomputable section

namespace ClassicalLanglands.Picard

section

variable {X : Scheme.{u}}

/-- The value of a function on an affine open set at a point given by a ring map. -/
theorem appLE_map_fromSpec {U : X.Opens} (hU : IsAffineOpen U) {R : CommRingCat.{u}}
    (φ : Γ(X, U) ⟶ R) (h : ⊤ ≤ (Spec.map φ ≫ hU.fromSpec) ⁻¹ᵁ U) :
    (Spec.map φ ≫ hU.fromSpec).appLE U ⊤ h = φ ≫ (Scheme.ΓSpecIso R).inv := by
  have e : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    exact (congrArg _ ((Spec Γ(X, U)).presheaf.map_id _)).trans (Category.comp_id _)
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ) hU.fromSpec U ⊤ ⊤ hU.fromSpec_preimage_self.ge
    le_top, e]
  exact ΓSpecIso_inv_appLE rfl _

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {R : Type u} [CommRing R] [Algebra k R]

/-- A point of an affine open set given by a ring map evaluates functions by it. -/
theorem pointHom_map_fromSpec {U : X.Opens} (hU : IsAffineOpen U) (σ : Γ(X, U) →+* R)
    (w : (Spec.map (CommRingCat.ofHom σ) ≫ hU.fromSpec) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (h : ⊤ ≤ (Spec.map (CommRingCat.ofHom σ) ≫ hU.fromSpec) ⁻¹ᵁ U) (a : Γ(X, U)) :
    pointHom w h a = σ a := by
  have e : (Spec.map (CommRingCat.ofHom σ) ≫ hU.fromSpec).appLE U ⊤ h ≫
      (Scheme.ΓSpecIso (.of R)).hom = CommRingCat.ofHom σ := by
    rw [appLE_map_fromSpec, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom e a

end

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {S : Type u} [CommRing S]
  [Algebra k S]

/-- The values of functions on `U × Spec S` at the graph of a point of an affine open set `U`. -/
theorem appLE_graph_productMap {U : X.left.Opens} (hU : IsAffineOpen U) [Algebra k Γ(X.left, U)]
    (j : Γ(X.left, U) →ₐ[k] S) {s : Spec (.of S) ⟶ (X ⊗ specOver k S).left}
    (h₁ : s ≫ (fst X (specOver k S)).left =
      Spec.map (CommRingCat.ofHom j.toRingHom) ≫ hU.fromSpec)
    (h₂ : s ≫ (snd X (specOver k S)).left = 𝟙 _) {W : (X ⊗ specOver k S).left.Opens}
    (hW : W = (fst X (specOver k S)).left ⁻¹ᵁ U)
    {e : S ⊗[k] Γ(X.left, U) →+* Γ((X ⊗ specOver k S).left, W)}
    (he : ∀ r a, e (r ⊗ₜ a) = baseFunctions (snd X (specOver k S)).left W r *
      (fst X (specOver k S)).left.appLE U W hW.le a) :
    ∃ hi : ⊤ ≤ s ⁻¹ᵁ W, ∀ z, s.appLE W ⊤ hi (e z) =
      (Scheme.ΓSpecIso (.of S)).inv (Algebra.TensorProduct.productMap (AlgHom.id k S) j z) := by
  have w : (Spec.map (CommRingCat.ofHom j.toRingHom) ≫ hU.fromSpec) ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k S)) := by
    rw [← h₁, Category.assoc, Over.w, ← Over.w (snd X (specOver k S)), ← Category.assoc, h₂]
    exact Category.id_comp _
  have hy : ⊤ ≤ (Spec.map (CommRingCat.ofHom j.toRingHom) ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_top
  obtain ⟨hi, h⟩ := appLE_graph h₁ h₂ w hy hW
  refine ⟨hi, fun z => RingHom.congr_fun (ringHom_tensor_ext (k := k)
    (φ := (s.appLE W ⊤ hi).hom.comp e) (ψ := (Scheme.ΓSpecIso (.of S)).inv.hom.comp
      (Algebra.TensorProduct.productMap (AlgHom.id k S) j).toRingHom) fun r a => ?_) z⟩
  refine (congrArg _ (he r a)).trans ((h r a).trans (congrArg _ ?_))
  rw [pointHom_map_fromSpec hU]
  exact (Algebra.TensorProduct.productMap_apply_tmul (AlgHom.id k S) j r a).symm

end ClassicalLanglands.Picard

end
