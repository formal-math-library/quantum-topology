/-
Products on objects that are presented by lifts through members of the class.
-/
import Canon.DGGPR.Proofs.StateSpace.Minimal.Presentation

/-!
# Products on presented objects

An object is presented when all morphisms to it from the class lift through a family of morphisms
and two lifts of one morphism from the unit are linked through pairs.  If an object and its product
with a second one are presented by a family and by the family tensored with the second object, and
products with the members are bijective, then so are those with the object itself.

## Main results

* `FieldTheoryResults.DGGPR.IsPresented.bijective_join`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Canon Canon.SpinTQFT DGGPR.StateSpace
open scoped TensorProduct

namespace FieldTheoryResults.DGGPR

universe w v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {k : Type w} [Field k]
  {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → k} {P : 𝒞 → Prop}

/-- The family `g` presents `X` through the pairs `c`, `c'`: all morphisms from the class lift,
the two composites of a pair agree, and two lifts of one morphism from the unit are linked. -/
structure IsPresented (P : 𝒞 → Prop) {X : 𝒞} {ι π : Type*} {R : ι → 𝒞} {D : π → 𝒞} {s t : π → ι}
    (g : ∀ i, R i ⟶ X) (c : ∀ p, D p ⟶ R (s p)) (c' : ∀ p, D p ⟶ R (t p)) : Prop where
  exists_lift : ∀ Q, P Q → ∀ f : Q ⟶ X, ∃ i F, F ≫ g i = f
  linked : ∀ i j (a : 𝟙_ 𝒞 ⟶ R i) (b : 𝟙_ 𝒞 ⟶ R j),
    a ≫ g i = b ≫ g j → Linked c c' ⟨i, a⟩ ⟨j, b⟩
  comm : ∀ p, c p ≫ g (s p) = c' p ≫ g (t p)

variable {X Y : 𝒞} {ι π : Type*} {R : ι → 𝒞} {D : π → 𝒞} {s t : π → ι}
  {g : ∀ i, R i ⟶ X} {c : ∀ p, D p ⟶ R (s p)} {c' : ∀ p, D p ⟶ R (t p)}

/-- **Products with a presented object.** If `X` and `X ⊗ Y` are presented by a family and by
that family beside `Y`, and products with the members are bijective, so are those with `X`. -/
theorem IsPresented.bijective_join (h1 : P (𝟙_ 𝒞)) (hX : IsPresented P g c c')
    (hXY : IsPresented P (fun i => g i ▷ Y) (fun p => c p ▷ Y) (fun p => c' p ▷ Y))
    (hR : ∀ i, Function.Bijective (TensorProduct.lift
      (FillingKernel.join (K := minimalKernel τ P) (X := R i) (Y := Y))))
    (hD : ∀ p, Function.Surjective (TensorProduct.lift
      (FillingKernel.join (K := minimalKernel τ P) (X := D p) (Y := Y)))) :
    Function.Bijective (TensorProduct.lift
      (FillingKernel.join (K := minimalKernel τ P) (X := X) (Y := Y))) := by
  set K := minimalKernel τ P
  let e := fun i => LinearEquiv.ofBijective _ (hR i)
  let lam : ∀ i, K.Space (R i ⊗ Y) →ₗ[k] K.Space X ⊗[k] K.Space Y := fun i =>
    TensorProduct.map (FillingKernel.map (g i)) LinearMap.id ∘ₗ (e i).symm.toLinearMap
  have hlam : ∀ i x, lam i (TensorProduct.lift FillingKernel.join x) =
      TensorProduct.map (FillingKernel.map (g i)) LinearMap.id x := fun i x =>
    congrArg (TensorProduct.map (FillingKernel.map (g i)) LinearMap.id) ((e i).symm_apply_apply x)
  have hnat : ∀ {Q Q' : 𝒞} (f : Q ⟶ Q') (x : K.Space Q ⊗[k] K.Space Y),
      FillingKernel.map (f ▷ Y) (TensorProduct.lift FillingKernel.join x) =
        TensorProduct.lift FillingKernel.join
          (TensorProduct.map (FillingKernel.map f) LinearMap.id x) := fun {Q Q'} f x => by
    refine LinearMap.congr_fun (f := FillingKernel.map (f ▷ Y) ∘ₗ
      TensorProduct.lift FillingKernel.join) (g := TensorProduct.lift FillingKernel.join ∘ₗ
        TensorProduct.map (FillingKernel.map f) LinearMap.id)
      (TensorProduct.ext' fun v w => ?_) x
    simp [← tensorHom_id, FillingKernel.map_tensorHom_join]
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_map_of_lifts h1 hXY.exists_lift hXY.linked lam fun p => by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hD p y
    have h : FillingKernel.map (K := K) (g (s p)) ∘ₗ FillingKernel.map (c p) =
        FillingKernel.map (g (t p)) ∘ₗ FillingKernel.map (c' p) :=
      FillingKernel.hom_ext fun z => by simp [Category.assoc, hX.comm p]
    simp only [LinearMap.comp_apply, hnat, hlam]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, h]
  refine ⟨Function.LeftInverse.injective (g := Φ) fun x => ?_,
    Function.RightInverse.surjective (g := Φ) fun y => ?_⟩
  · refine LinearMap.congr_fun (f := Φ ∘ₗ TensorProduct.lift FillingKernel.join)
      (g := LinearMap.id) (TensorProduct.ext' fun v w => ?_) x
    refine LinearMap.congr_fun (f := Φ ∘ₗ (FillingKernel.join.flip w))
      (g := (TensorProduct.mk k _ _).flip w) (FillingKernel.hom_ext fun z => ?_) v
    obtain ⟨i, a, rfl⟩ := hX.exists_lift _ h1 z
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    have h := hnat (g i) (K.classOf a ⊗ₜ[k] w)
    simp only [TensorProduct.lift.tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      FillingKernel.map_classOf] at h
    rw [← h]
    have h' := LinearMap.congr_fun (hΦ i) (TensorProduct.lift FillingKernel.join
      (K.classOf a ⊗ₜ[k] w))
    rw [LinearMap.comp_apply, hlam] at h'
    simpa using h'
  · refine LinearMap.congr_fun (f := TensorProduct.lift FillingKernel.join ∘ₗ Φ)
      (g := LinearMap.id) (FillingKernel.hom_ext fun z => ?_) y
    obtain ⟨i, a, rfl⟩ := hXY.exists_lift _ h1 z
    obtain ⟨x, hx⟩ := (hR i).2 (K.classOf a)
    have h := LinearMap.congr_fun (hΦ i) (K.classOf a)
    rw [LinearMap.comp_apply, FillingKernel.map_classOf, ← hx, hlam] at h
    rw [LinearMap.comp_apply, h, ← hnat, hx, FillingKernel.map_classOf, LinearMap.id_apply]

end FieldTheoryResults.DGGPR

end
