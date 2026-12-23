/-
Products of the spaces of a kernel on fillings along presentations.
-/
import Canon.Lemmas.CategoryTheory.FillingKernel

/-!
# Products along presentations

Let morphisms `g i : R i ⟶ X` generate the space of `X`, and let pairs of morphisms to the `R i`
agree after them.  If beside `Y` every compatible family of maps on the `R i ⊗ Y` descends to
`X ⊗ Y`, and the products are bijective on the `R i` and surjective on the sources of the pairs,
then the product of the spaces of `X` and `Y` is bijective.

## Main results

* `Canon.FillingKernel.bijective_join_of_presentation`.
* `Canon.FillingKernel.bijective_join_swap`: the symmetric statement.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.FillingKernel

universe w v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {k : Type w} [Field k]
  {K : FillingKernel 𝒞 k}

theorem map_whiskerRight_join {X X' Y : 𝒞} (f : X ⟶ X') (v : K.Space X) (w : K.Space Y) :
    map (f ▷ Y) (join v w) = join (map f v) w := by
  rw [← tensorHom_id, map_tensorHom_join, map_id, LinearMap.id_apply]

/-- **Products along a presentation.** -/
theorem bijective_join_of_presentation {X Y : 𝒞} {ι π : Type*} {R : ι → 𝒞} {D : π → 𝒞}
    {g : ∀ i, R i ⟶ X} {s t : π → ι} {c : ∀ p, D p ⟶ R (s p)} {c' : ∀ p, D p ⟶ R (t p)}
    (hsquare : ∀ p, c p ≫ g (s p) = c' p ≫ g (t p))
    (hgen : ⨆ i, LinearMap.range (map (K := K) (g i)) = ⊤)
    (hgenY : ⨆ i, LinearMap.range (map (K := K) (g i ▷ Y)) = ⊤)
    (hdesc : ∀ lam : ∀ i, K.Space (R i ⊗ Y) →ₗ[k] K.Space X ⊗[k] K.Space Y,
      (∀ p, lam (s p) ∘ₗ map (c p ▷ Y) = lam (t p) ∘ₗ map (c' p ▷ Y)) →
        ∃ Λ : K.Space (X ⊗ Y) →ₗ[k] K.Space X ⊗[k] K.Space Y, ∀ i,
          Λ ∘ₗ map (g i ▷ Y) = lam i)
    (hR : ∀ i, Function.Bijective (TensorProduct.lift (join (K := K) (X := R i) (Y := Y))))
    (hD : ∀ p, Function.Surjective (TensorProduct.lift (join (K := K) (X := D p) (Y := Y)))) :
    Function.Bijective (TensorProduct.lift (join (K := K) (X := X) (Y := Y))) := by
  let e := fun i => LinearEquiv.ofBijective _ (hR i)
  obtain ⟨Λ, hΛ⟩ := hdesc
    (fun i => (map (K := K) (g i)).rTensor _ ∘ₗ (e i).symm.toLinearMap) (fun p => by
      refine LinearMap.ext fun z => ?_
      obtain ⟨z, rfl⟩ := hD p z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [_root_.map_add, ha, hb]
      | tmul v w =>
        have h : ∀ i (f : D p ⟶ R i), (e i).symm (map (f ▷ Y) (join v w)) = map f v ⊗ₜ[k] w :=
          fun i f => (e i).symm_apply_eq.2 (map_whiskerRight_join f v w)
        simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearEquiv.coe_coe, h,
          LinearMap.rTensor_tmul, map_map, hsquare])
  have hleft : Λ ∘ₗ TensorProduct.lift join = LinearMap.id := by
    refine TensorProduct.ext' fun v w => ?_
    suffices h : ∀ i, (TensorProduct.mk k (K.Space X) (K.Space Y)).flip w ∘ₗ map (g i) =
        Λ ∘ₗ join.flip w ∘ₗ map (g i) by
      have hle : ⊤ ≤ LinearMap.eqLocus ((TensorProduct.mk k (K.Space X) (K.Space Y)).flip w)
          (Λ ∘ₗ join.flip w) := by
        rw [← hgen]
        refine iSup_le fun i => ?_
        rintro _ ⟨u, rfl⟩
        exact LinearMap.congr_fun (h i) u
      exact (hle (x := v) trivial).symm
    intro i
    refine LinearMap.ext fun u => ?_
    have h1 := LinearMap.congr_fun (hΛ i) (join u w)
    simp only [LinearMap.comp_apply, map_whiskerRight_join] at h1
    have h2 : (e i).symm (join u w) = u ⊗ₜ[k] w := (e i).symm_apply_eq.2 rfl
    simp only [LinearEquiv.coe_coe, h2, LinearMap.rTensor_tmul] at h1
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, h1]
  have hright : TensorProduct.lift join ∘ₗ Λ = LinearMap.id := by
    have hle : ⊤ ≤ LinearMap.eqLocus (TensorProduct.lift join ∘ₗ Λ)
        (LinearMap.id : K.Space (X ⊗ Y) →ₗ[k] _) := by
      rw [← hgenY]
      refine iSup_le fun i => ?_
      rintro _ ⟨z, rfl⟩
      obtain ⟨z, rfl⟩ := (e i).surjective z
      show TensorProduct.lift join (Λ (map (g i ▷ Y) (e i z))) = map (g i ▷ Y) (e i z)
      rw [show Λ (map (g i ▷ Y) (e i z)) = _ from LinearMap.congr_fun (hΛ i) (e i z)]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      have h : TensorProduct.lift (join (K := K) (X := X) (Y := Y)) ∘ₗ (map (g i)).rTensor _ =
          map (g i ▷ Y) ∘ₗ TensorProduct.lift join :=
        TensorProduct.ext' fun u w => by simp [map_whiskerRight_join]
      exact LinearMap.congr_fun h z
    exact LinearMap.ext fun x => hle (x := x) trivial
  exact ⟨fun a b h => (LinearMap.congr_fun hleft a).symm.trans
    ((congrArg Λ h).trans (LinearMap.congr_fun hleft b)),
    fun x => ⟨Λ x, LinearMap.congr_fun hright x⟩⟩

/-- Products are bijective on a pair when they are on the exchanged pair. -/
theorem bijective_join_swap [SymmetricCategory 𝒞] {X Y : 𝒞}
    (h : Function.Bijective (TensorProduct.lift (join (K := K) (X := Y) (Y := X)))) :
    Function.Bijective (TensorProduct.lift (join (K := K) (X := X) (Y := Y))) := by
  let b : K.Space (Y ⊗ X) ≃ₗ[k] K.Space (X ⊗ Y) :=
    LinearEquiv.ofLinearMap (map (β_ Y X).hom) (map (β_ X Y).hom)
      (LinearMap.ext fun z => by
        rw [LinearMap.comp_apply, map_map, SymmetricCategory.symmetry, map_id])
      (LinearMap.ext fun z => by
        rw [LinearMap.comp_apply, map_map, SymmetricCategory.symmetry, map_id])
  have e : TensorProduct.lift (join (K := K) (X := X) (Y := Y)) = b.toLinearMap ∘ₗ
      TensorProduct.lift join ∘ₗ (TensorProduct.comm k (K.Space X) (K.Space Y)).toLinearMap :=
    TensorProduct.ext' fun v w => (map_braiding_join w v).symm
  rw [e]
  exact b.bijective.comp (h.comp (TensorProduct.comm k _ _).bijective)

end Canon.FillingKernel

end
