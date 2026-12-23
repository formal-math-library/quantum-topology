import Canon.Lemmas.DerivedGeometry.Covectors.Basic
import Canon.Lemmas.DerivedGeometry.Covectors.Vertical

/-!
# Covectors of prestacks in terms of a chart

A covector of a prestack is determined by its coordinates on a smooth chart.  Numbers are the
coordinates of a covector if they give the same value on all lifts of a tangent vector to the chart.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.HasLiftValues`: the condition on the numbers.

## Main results

* `DerivedGeometry.ClassicalPrestack.Covector.sum_eq_zero_of_isVertical`: covectors vanish on
  vertical fields.
* `DerivedGeometry.ClassicalPrestack.HasLiftValues.exists_covector`: the covector.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {w w' x : X.obj} {n : ℕ}
  (c : CoordinateSystem k (X.p.obj w) (Fin n))

/-- A linear map that vanishes on the kernel of a surjective one factors through it. -/
private theorem exists_comp_eq {A M N Q : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup Q] [Module A Q] {φ : M →ₗ[A] N} {ψ : M →ₗ[A] Q}
    (hφ : Function.Surjective φ) (h : ∀ a, φ a = 0 → ψ a = 0) : ∃ θ : N →ₗ[A] Q, θ ∘ₗ φ = ψ :=
  ⟨(LinearMap.ker φ).liftQ ψ h ∘ₗ (φ.quotKerEquivOfSurjective hφ).symm.toLinearMap,
    LinearMap.ext fun a => congrArg _ (φ.quotKerEquivOfSurjective_symm_apply hφ a)⟩

/-- The value of a covector on a tangent vector in coordinates on a point. -/
theorem Covector.toFun_eq_sum (ξ : Covector x) (m : w ⟶ w') (g : w' ⟶ x)
    (D : tangentVectors (X.p.map g).hom) :
    ξ.toFun g D = ∑ l, D.1 ((X.p.map m).hom (c.coord l)) * ξ.coordinates c (m ≫ g) l := by
  rw [← ξ.map_comp m, c.eq_sum_tangentVector (X.p.map (m ≫ g)).hom ⟨_, _⟩, map_sum]
  exact Finset.sum_congr rfl fun l _ => map_smul _ _ _

/-- **The covectors of a prestack vanish on vertical fields.** -/
theorem Covector.sum_eq_zero_of_isVertical (ξ : Covector x) (g : w ⟶ x)
    {D : X.p.obj w →ₗ[k] X.p.obj w} (hD : IsVertical D) :
    ∑ l, (X.p.map g).hom (D (c.coord l)) * ξ.coordinates c g l = 0 := by
  obtain ⟨t, a, b, p, E, hE, ha, hb, hEa, hEb⟩ := hD
  let E' : tangentVectors (X.p.map (p ≫ g)).hom :=
    ⟨(X.p.map g).hom.toLinearMap ∘ₗ E, fun r s => by simp [hE r s]⟩
  have h := (ξ.toFun_eq_sum c b (p ≫ g) E').symm.trans (ξ.toFun_eq_sum c a (p ≫ g) E')
  rw [← Category.assoc, hb, Category.id_comp] at h
  simpa [E', hEa, hEb] using h

/-- Numbers that give the same value on all lifts of a tangent vector to a chart. -/
def HasLiftValues (g : w ⟶ x) (η : Fin n → X.p.obj x) : Prop :=
  ∀ ⦃t : X.obj⦄ (p : t ⟶ x) (f f' : w ⟶ t), f ≫ p = g → f' ≫ p = g →
    ∀ E ∈ tangentVectors (X.p.map p).hom,
      ∑ l, E ((X.p.map f).hom (c.coord l)) * η l = ∑ l, E ((X.p.map f').hom (c.coord l)) * η l

namespace HasLiftValues

variable {c} {g : w ⟶ x} {η : Fin n → X.p.obj x} (hη : HasLiftValues c g η)

include hη

/-- The value on a vertical vector is zero. -/
theorem sum_eq_zero {v : X.obj} {m : w ⟶ v} {n : w' ⟶ v} {t : v ⟶ x}
    (hm : m ≫ t = g) {E : X.p.obj v →ₗ[k] X.p.obj x} (hE : E ∈ tangentVectors (X.p.map t).hom)
    (h0 : ∀ a, E ((X.p.map n).hom a) = 0) :
    ∑ l, E ((X.p.map m).hom (c.coord l)) * η l = 0 := by
  let K := X.p.obj x
  have h1 : E 1 = 0 := by simpa using hE 1 1
  let α : X.p.obj v →ₐ[k] DualNumber K :=
    { toFun := fun a => .inl ((X.p.map t).hom a) + .inr (E a)
      map_one' := by ext <;> simp [h1]
      map_mul' := fun a b => by ext <;> simp [hE a b, mul_comm (E a)]
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp
      commutes' := fun a => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1]
        ext <;> simp [Algebra.algebraMap_eq_smul_one] }
  obtain ⟨s, i, e, hi⟩ := X.exists_lift_iso v (S := .of k (DualNumber K)) (CommAlgCat.ofHom α)
  have he : e.hom ≫ e.inv = 𝟙 _ := e.hom_inv_id
  obtain ⟨p, hp, hip⟩ := X.exists_factor i t
    (e.inv ≫ CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K K)) (by
      rw [hi, Category.assoc, reassoc_of% he]
      ext a
      simp [α])
  obtain ⟨χ, hχ, hnχ⟩ := X.exists_factor (n ≫ t) (n ≫ i)
    (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k K K) ≫ e.hom) (by
      rw [Functor.map_comp, Functor.map_comp, hi, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ e.hom) (CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))
      change TrivSqZeroExt.inl ((X.p.map t).hom ((X.p.map n).hom a)) +
        TrivSqZeroExt.inr (E ((X.p.map n).hom a)) = _
      rw [h0, TrivSqZeroExt.inr_zero, add_zero]
      rfl)
  have hχp : χ ≫ p = 𝟙 x := X.hom_ext_of_factor (n ≫ t) (by
    rw [Functor.map_comp, hχ, hp, Category.assoc, reassoc_of% he, CategoryTheory.Functor.map_id]
    rfl) (by rw [← Category.assoc, hnχ, Category.assoc, hip, Category.comp_id])
  let F : X.p.obj s →ₗ[k] K :=
    ((TrivSqZeroExt.sndHom K K).restrictScalars k) ∘ₗ e.inv.hom.toLinearMap
  have hF : F ∈ tangentVectors (X.p.map p).hom := fun a b => by
    rw [hp]
    simp [F, mul_comm]
  have h2 := hη p (m ≫ i) (g ≫ χ) (by rw [Category.assoc, hip, hm])
    (by rw [Category.assoc, hχp, Category.comp_id]) F hF
  have h3 (y : DualNumber K) : F (e.hom.hom y) = y.snd := by
    change (e.inv.hom (e.hom.hom y)).snd = y.snd
    rw [← CommAlgCat.comp_apply, he]
    rfl
  have h4 (a : X.p.obj w) : F ((X.p.map (m ≫ i)).hom a) = E ((X.p.map m).hom a) := by
    rw [Functor.map_comp, hi]
    refine (h3 (.inl ((X.p.map t).hom ((X.p.map m).hom a)) + .inr (E ((X.p.map m).hom a)))).trans ?_
    simp
  have h5 (a : X.p.obj w) : F ((X.p.map (g ≫ χ)).hom a) = 0 := by
    rw [Functor.map_comp, hχ]
    exact (h3 (.inl ((X.p.map g).hom a))).trans (TrivSqZeroExt.snd_inl K _)
  simpa only [h4, h5, zero_mul, Finset.sum_const_zero] using h2

variable (hw : X.HasInfinitesimalLifting w)
  (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
    ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include hw hc

/-- The functional that the numbers define on the tangent vectors of any point. -/
theorem exists_functional (g' : w' ⟶ x) :
    ∃ θ : tangentVectors (X.p.map g').hom →ₗ[X.p.obj x] X.p.obj x,
      ∀ ⦃t : X.obj⦄ (p : t ⟶ x) (f : w ⟶ t) (f' : w' ⟶ t) (_ : f ≫ p = g) (_ : f' ≫ p = g')
        (E : X.p.obj t →ₗ[k] X.p.obj x) (_ : E ∈ tangentVectors (X.p.map p).hom)
        (D : tangentVectors (X.p.map g').hom) (_ : E ∘ₗ (X.p.map f').hom.toLinearMap = D.1),
        θ D = ∑ l, E ((X.p.map f).hom (c.coord l)) * η l := by
  obtain ⟨v, m, n, hv⟩ := hc w'
  obtain ⟨t, ⟨hm, rfl⟩, -⟩ := hv g g'
  have hn := formallySmooth_of_coproduct hw m n fun _ f g => hv f g
  let φ : tangentVectors (X.p.map t).hom →ₗ[X.p.obj x] tangentVectors (X.p.map (n ≫ t)).hom :=
    { toFun := fun E => ⟨_, comp_mem_tangentVectors n t E.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ψ : tangentVectors (X.p.map t).hom →ₗ[X.p.obj x] X.p.obj x :=
    { toFun := fun E => ∑ l, E.1 ((X.p.map m).hom (c.coord l)) * η l
      map_add' := fun E F => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a E => by simp [Finset.mul_sum, mul_assoc] }
  have hφ : Function.Surjective φ := fun ⟨D, hD⟩ => by
    obtain ⟨E, hE, hED⟩ := exists_tangentVector_comp_eq hn (X.p.map t).hom (D := D)
      (by rwa [Functor.map_comp] at hD)
    exact ⟨⟨E, hE⟩, Subtype.ext hED⟩
  have hψ (E : tangentVectors (X.p.map t).hom) (hE : φ E = 0) : ψ E = 0 :=
    hη.sum_eq_zero hm E.2 fun a => LinearMap.congr_fun (congrArg Subtype.val hE) a
  obtain ⟨θ, hθ⟩ := exists_comp_eq (A := X.p.obj x) (M := tangentVectors (X.p.map t).hom)
    (N := tangentVectors (X.p.map (n ≫ t)).hom) (Q := X.p.obj x) hφ hψ
  refine ⟨θ, fun t' p f f' hf hf' E hE D hD => ?_⟩
  obtain ⟨u, ⟨rfl, rfl⟩, -⟩ := hv f f'
  obtain rfl : u ≫ p = t := (hv g (n ≫ t)).unique
    ⟨by rw [← Category.assoc, hf], by rw [← Category.assoc, hf']⟩ ⟨hm, rfl⟩
  have h1 : D = φ ⟨_, comp_mem_tangentVectors u p hE⟩ := Subtype.ext (hD.symm.trans
    (LinearMap.ext fun a => by simp [φ]))
  rw [h1, ← LinearMap.comp_apply, hθ]
  simp [ψ]

/-- **The covector with given coordinates on a chart**. -/
theorem exists_covector : ∃ ξ : Covector x, ξ.coordinates c g = η := by
  choose θ hθ using fun (w' : X.obj) (g' : w' ⟶ x) => hη.exists_functional hw hc g'
  refine ⟨⟨fun w' g' => θ w' g', fun w₁ w₂ m g' ⟨D, hD⟩ => ?_⟩, funext fun l => ?_⟩
  · obtain ⟨v, i, j, hv⟩ := hc w₂
    obtain ⟨t, ⟨hi, rfl⟩, -⟩ := hv g g'
    obtain ⟨E, hE, rfl⟩ := exists_tangentVector_comp_eq (formallySmooth_of_coproduct hw i j
      fun _ f g => hv f g) (X.p.map t).hom (D := D) (by rwa [Functor.map_comp] at hD)
    rw [hθ _ _ t i j hi rfl E hE _ rfl]
    exact hθ _ _ t i (m ≫ j) hi (Category.assoc _ _ _) E hE _
      (LinearMap.ext fun a => by simp)
  · refine (hθ w g g (𝟙 w) (𝟙 w) (Category.id_comp g) (Category.id_comp g) _
      (c.tangentVector (X.p.map g).hom l).2 _ (LinearMap.ext fun a => by simp)).trans ?_
    classical
    simp [CoordinateSystem.tangentVector, apply_ite (X.p.map g).hom]

end HasLiftValues

end DerivedGeometry.ClassicalPrestack
