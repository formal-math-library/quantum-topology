/-
Automorphisms of an extension to holomorphic functions and their action on points and fibres.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Canon.AlgebraicGeometry.Analytic.HolomorphicExtension

/-!
# Automorphisms of `Ô(A) ⊗[A] U` over maps of points

Suppose `f ↦ f ⊗ 1` is injective and some automorphisms of `Ô(A) ⊗[A] U` restrict on `Ô(A)` to
composition with bijections of the points that keep holomorphy.  Then every element of the group
they generate does so, for exactly one bijection of the points, and induces isomorphisms of the
fibre algebras.

## Main results

* `Algebra.HolomorphicExtension.exists_pointAction`: the action on the points, its orbits and
  the isomorphisms of fibres.
-/

noncomputable section

open TensorProduct

namespace Algebra

namespace HolomorphicExtension

variable {A : Type*} [CommRing A] [Algebra ℂ A] {U : Type*} [Ring U] [Algebra A U]

/-- `σ` restricts on `Ô(A)` to composition with the bijection `ψ` of the points. -/
def IsPullback (σ : HolomorphicExtension A U ≃ₐ[ℂ] HolomorphicExtension A U)
    (ψ : (A →ₐ[ℂ] ℂ) ≃ (A →ₐ[ℂ] ℂ)) : Prop :=
  (∀ f : (A →ₐ[ℂ] ℂ) → ℂ, f ∈ holomorphicFunctions A ↔ f ∘ ψ ∈ holomorphicFunctions A) ∧
    ∀ f g : holomorphicFunctions A, g.1 = f.1 ∘ ψ → σ (f ⊗ₜ[A] (1 : U)) = g ⊗ₜ[A] (1 : U)

namespace IsPullback

variable {σ τ : HolomorphicExtension A U ≃ₐ[ℂ] HolomorphicExtension A U}
  {ψ ψ' : (A →ₐ[ℂ] ℂ) ≃ (A →ₐ[ℂ] ℂ)}

/-- The identity is a pullback. -/
theorem one : IsPullback (1 : HolomorphicExtension A U ≃ₐ[ℂ] HolomorphicExtension A U)
    (Equiv.refl _) :=
  ⟨fun _ => Iff.rfl, fun _ _ h => by rw [Subtype.ext h]; rfl⟩

/-- Pullbacks compose, in the opposite order on the points. -/
theorem mul (hσ : IsPullback σ ψ) (hτ : IsPullback τ ψ') :
    IsPullback (σ * τ) (ψ.trans ψ') :=
  ⟨fun f => (hτ.1 f).trans (hσ.1 _), fun f g h => by
    rw [AlgEquiv.mul_apply, hτ.2 f ⟨f.1 ∘ ψ', (hτ.1 _).1 f.2⟩ rfl]
    exact hσ.2 _ g h⟩

/-- Pullbacks invert. -/
theorem inv (hσ : IsPullback σ ψ) : IsPullback σ⁻¹ ψ.symm := by
  have hiff : ∀ f : (A →ₐ[ℂ] ℂ) → ℂ,
      f ∈ holomorphicFunctions A ↔ f ∘ ψ.symm ∈ holomorphicFunctions A := fun f => by
    rw [hσ.1 (f ∘ ψ.symm), Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  refine ⟨hiff, fun f g h => σ.injective ?_⟩
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  refine (hσ.2 g f ?_).symm
  rw [h, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- A pullback maps `Ô(A)` onto itself. -/
theorem image_range (hσ : IsPullback σ ψ) :
    σ '' Set.range (fun f : holomorphicFunctions A => f ⊗ₜ[A] (1 : U)) =
      Set.range (fun f : holomorphicFunctions A => f ⊗ₜ[A] (1 : U)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨⟨_, (hσ.1 _).1 f.2⟩, (hσ.2 f _ rfl).symm⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨_, ⟨⟨g.1 ∘ ψ.symm, (hσ.inv.1 _).1 g.2⟩, rfl⟩, hσ.2 _ g ?_⟩
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

variable (hinj : Function.Injective
  (fun f : holomorphicFunctions A => f ⊗ₜ[A] (1 : U)))

include hinj

/-- An automorphism is a pullback along at most one bijection. -/
theorem unique (hσ : IsPullback σ ψ) (hσ' : IsPullback σ ψ') : ψ = ψ' := by
  refine Equiv.ext fun χ => AlgHom.ext fun a => ?_
  have e := hinj ((hσ.2 (toHolomorphic A a) ⟨_, (hσ.1 _).1 (toHolomorphic A a).2⟩ rfl).symm.trans
    (hσ'.2 (toHolomorphic A a) ⟨_, (hσ'.1 _).1 (toHolomorphic A a).2⟩ rfl))
  exact congrFun (congrArg Subtype.val e) χ

end IsPullback

/-! ### Fibres -/

variable [Algebra ℂ U] [IsScalarTower ℂ A U]

variable (U) in
/-- The congruence of the fibre of `U` at a point. -/
abbrev fibreCon (χ : A →ₐ[ℂ] ℂ) : RingCon U :=
  (TwoSidedIdeal.span (algebraMap A U '' {z | χ z = 0})).ringCon

/-- In the fibre at `χ` an element of `A` is its value. -/
theorem fibreCon_mk_algebraMap (χ : A →ₐ[ℂ] ℂ) (a : A) :
    (fibreCon U χ).mk' (algebraMap A U a) = algebraMap ℂ (fibreCon U χ).Quotient (χ a) := by
  rw [← RingCon.coe_algebraMap]
  refine Quotient.sound' ((TwoSidedIdeal.rel_iff _ _ _).2 (TwoSidedIdeal.subset_span
    ⟨a - algebraMap ℂ A (χ a), ?_, ?_⟩))
  · simp
  · rw [map_sub, ← IsScalarTower.algebraMap_apply]

variable (U) in
/-- Evaluation at a point, `f ⊗ u ↦ f χ • u`, as an additive map. -/
def evalAddHom (χ : A →ₐ[ℂ] ℂ) : HolomorphicExtension A U →+ (fibreCon U χ).Quotient :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk'
      (fun f : holomorphicFunctions A => AddMonoidHom.mk'
        (fun u : U => f.1 χ • (fibreCon U χ).mk' u) fun u v => by rw [map_add, smul_add])
      fun f g => AddMonoidHom.ext fun u => by
        show (f.1 χ + g.1 χ) • (fibreCon U χ).mk' u = _
        rw [add_smul]
        rfl)
    fun a f u => by
      show (a • f).1 χ • (fibreCon U χ).mk' u = f.1 χ • (fibreCon U χ).mk' (a • u)
      rw [Algebra.smul_def a u, map_mul, fibreCon_mk_algebraMap, ← Algebra.smul_def, smul_smul,
        Algebra.smul_def a f]
      congr 1
      exact mul_comm _ _

/-- The value of evaluation at an elementary tensor. -/
theorem evalAddHom_tmul (χ : A →ₐ[ℂ] ℂ) (f : holomorphicFunctions A) (u : U) :
    evalAddHom U χ (f ⊗ₜ[A] u) = f.1 χ • (fibreCon U χ).mk' u :=
  rfl

variable (U) in
/-- Evaluation at a point. -/
def evalHom (χ : A →ₐ[ℂ] ℂ) : HolomorphicExtension A U →ₐ[ℂ] (fibreCon U χ).Quotient where
  toFun := evalAddHom U χ
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    rw [Algebra.TensorProduct.one_def, evalAddHom_tmul, map_one]
    exact one_smul _ _
  map_mul' x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f u =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul g v =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, evalAddHom_tmul, evalAddHom_tmul,
          evalAddHom_tmul, map_mul, smul_mul_smul_comm]
        rfl
      | add a b ha hb => rw [mul_add, map_add, map_add, mul_add, ha, hb]
    | add a b ha hb => rw [add_mul, map_add, map_add, add_mul, ha, hb]
  commutes' c := by
    rw [Algebra.TensorProduct.algebraMap_apply, evalAddHom_tmul, map_one]
    exact (Algebra.algebraMap_eq_smul_one c).symm

/-- The value of evaluation. -/
theorem evalHom_tmul (χ : A →ₐ[ℂ] ℂ) (f : holomorphicFunctions A) (u : U) :
    evalHom U χ (f ⊗ₜ[A] u) = f.1 χ • (fibreCon U χ).mk' u :=
  rfl

/-- `u ↦ 1 ⊗ u`. -/
def includeRightComplex : U →ₐ[ℂ] HolomorphicExtension A U :=
  { (Algebra.TensorProduct.includeRight : U →ₐ[A] HolomorphicExtension A U).toRingHom with
    commutes' := fun c => by
      show (1 : holomorphicFunctions A) ⊗ₜ[A] algebraMap ℂ U c = _
      rw [Algebra.TensorProduct.algebraMap_apply, IsScalarTower.algebraMap_apply ℂ A U,
        Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul', ← Algebra.algebraMap_eq_smul_one,
        ← IsScalarTower.algebraMap_apply] }

/-- The value of `includeRightComplex`. -/
theorem includeRightComplex_apply (u : U) :
    includeRightComplex (A := A) u = (1 : holomorphicFunctions A) ⊗ₜ[A] u :=
  rfl

namespace IsPullback

variable {σ : HolomorphicExtension A U ≃ₐ[ℂ] HolomorphicExtension A U}
  {ψ : (A →ₐ[ℂ] ℂ) ≃ (A →ₐ[ℂ] ℂ)}

/-- The map of fibres of a pullback, from the fibre at the image. -/
theorem exists_fibreHom (hσ : IsPullback σ ψ) (χ : A →ₐ[ℂ] ℂ) :
    ∃ e : (fibreCon U (ψ χ)).Quotient →ₐ[ℂ] (fibreCon U χ).Quotient,
      ∀ x, e (evalHom U (ψ χ) x) = evalHom U χ (σ x) := by
  let h : U →ₐ[ℂ] (fibreCon U χ).Quotient :=
    (evalHom U χ).comp (σ.toAlgHom.comp includeRightComplex)
  have hker : fibreCon U (ψ χ) ≤ RingCon.ker h.toRingHom := by
    have hspan : TwoSidedIdeal.span (algebraMap A U '' {z | ψ χ z = 0}) ≤
        TwoSidedIdeal.ker h.toRingHom := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      show evalHom U χ (σ ((1 : holomorphicFunctions A) ⊗ₜ[A] algebraMap A U z)) = 0
      rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul',
        ← Algebra.algebraMap_eq_smul_one,
        hσ.2 (algebraMap A (holomorphicFunctions A) z)
          ⟨_, (hσ.1 _).1 (algebraMap A (holomorphicFunctions A) z).2⟩ rfl, evalHom_tmul]
      exact (congrArg (· • _) (hz : ψ χ z = 0)).trans (zero_smul ℂ _)
    intro a b hab
    exact TwoSidedIdeal.ringCon_le_iff.1 hspan hab
  refine ⟨(fibreCon U (ψ χ)).liftₐ h hker, fun x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f u =>
    have e : f ⊗ₜ[A] u = (f ⊗ₜ[A] (1 : U)) * includeRightComplex (A := A) u := by
      rw [includeRightComplex_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [evalHom_tmul, map_smul, e, map_mul, map_mul,
      hσ.2 f ⟨_, (hσ.1 _).1 f.2⟩ rfl, evalHom_tmul, map_one, Algebra.smul_mul_assoc, one_mul]
    exact congrArg (_ • ·) (RingCon.liftₐ_mk _ h hker u)
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **The isomorphism of fibres of a pullback.** -/
theorem exists_fibreEquiv (hσ : IsPullback σ ψ) {χ χ' : A →ₐ[ℂ] ℂ} (h : ψ χ = χ') :
    ∃ e : (fibreCon U χ').Quotient ≃ₐ[ℂ] (fibreCon U χ).Quotient,
      ∀ (u : U) (m : ℕ) (f : Fin m → holomorphicFunctions A) (v : Fin m → U),
        σ (1 ⊗ₜ[A] u) = ∑ j, f j ⊗ₜ[A] v j →
          e ((fibreCon U χ').mk' u) = ∑ j, (f j).1 χ • (fibreCon U χ).mk' (v j) := by
  subst h
  obtain ⟨e₁, h₁⟩ := hσ.exists_fibreHom χ
  obtain ⟨e₂, h₂⟩ : ∃ e : (fibreCon U χ).Quotient →ₐ[ℂ] (fibreCon U (ψ χ)).Quotient,
      ∀ x, e (evalHom U χ x) = evalHom U (ψ χ) (σ⁻¹ x) := by
    have h' := hσ.inv.exists_fibreHom (ψ χ)
    rwa [Equiv.symm_apply_apply] at h'
  have hsurj : ∀ (χ : A →ₐ[ℂ] ℂ) (q : (fibreCon U χ).Quotient), ∃ x, evalHom U χ x = q := by
    intro χ q
    obtain ⟨u, rfl⟩ := RingCon.mk'_surjective _ q
    exact ⟨1 ⊗ₜ[A] u, by rw [evalHom_tmul]; exact one_smul ℂ _⟩
  refine ⟨AlgEquiv.ofAlgHom e₁ e₂ (AlgHom.ext fun q => ?_) (AlgHom.ext fun q => ?_),
    fun u m f v hu => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj χ q
    rw [AlgHom.comp_apply, h₂, h₁, ← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl
  · obtain ⟨x, rfl⟩ := hsurj (ψ χ) q
    rw [AlgHom.comp_apply, h₁, h₂, ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl
  · have hu' : (fibreCon U (ψ χ)).mk' u =
        evalHom U (ψ χ) ((1 : holomorphicFunctions A) ⊗ₜ[A] u) := by
      rw [evalHom_tmul]
      exact (one_smul ℂ _).symm
    rw [AlgEquiv.ofAlgHom_apply, hu', h₁, hu, map_sum]
    exact Finset.sum_congr rfl fun j _ => evalHom_tmul χ (f j) (v j)

end IsPullback

/-- **The group generated by pullbacks acts on the points.**  The actions of its elements are
determined, those of the generators are the given ones, the orbits are the classes of the
relation of one step of a generator, and each element gives isomorphisms of fibres. -/
theorem exists_pointAction {J : Type*}
    (hinj : Function.Injective (fun f : holomorphicFunctions A => f ⊗ₜ[A] (1 : U)))
    (s : J → (HolomorphicExtension A U ≃ₐ[ℂ] HolomorphicExtension A U))
    (φ : J → ((A →ₐ[ℂ] ℂ) ≃ (A →ₐ[ℂ] ℂ)))
    (hφ : ∀ j, ∀ f ∈ holomorphicFunctions A, f ∘ φ j ∈ holomorphicFunctions A)
    (hφ' : ∀ j, ∀ f ∈ holomorphicFunctions A, f ∘ (φ j).symm ∈ holomorphicFunctions A)
    (hs : ∀ j (f : holomorphicFunctions A),
      s j (f ⊗ₜ[A] (1 : U)) = (⟨f.1 ∘ φ j, hφ j _ f.2⟩ : holomorphicFunctions A) ⊗ₜ[A] (1 : U)) :
    ∃ star : Subgroup.closure (Set.range s) → ((A →ₐ[ℂ] ℂ) ≃ (A →ₐ[ℂ] ℂ)),
      (∀ σ : Subgroup.closure (Set.range s),
        σ.1 '' Set.range (fun f : holomorphicFunctions A => f ⊗ₜ[A] (1 : U)) =
            Set.range (fun f : holomorphicFunctions A => f ⊗ₜ[A] (1 : U)) ∧
          (∀ f : (A →ₐ[ℂ] ℂ) → ℂ, f ∈ holomorphicFunctions A ↔
            f ∘ star σ ∈ holomorphicFunctions A) ∧
          ∀ f g : holomorphicFunctions A, g.1 = f.1 ∘ star σ →
            σ.1 (f ⊗ₜ[A] (1 : U)) = g ⊗ₜ[A] (1 : U)) ∧
      (∀ j, star ⟨s j, Subgroup.subset_closure ⟨j, rfl⟩⟩ = φ j) ∧
      (∀ χ χ', (∃ σ, star σ χ = χ') ↔ Relation.EqvGen (fun x y => ∃ j, φ j x = y) χ χ') ∧
      ∀ σ χ χ', star σ χ = χ' →
        ∃ e : (fibreCon U χ').Quotient ≃ₐ[ℂ] (fibreCon U χ).Quotient,
          ∀ (u : U) (m : ℕ) (f : Fin m → holomorphicFunctions A) (v : Fin m → U),
            σ.1 (1 ⊗ₜ[A] u) = ∑ j, f j ⊗ₜ[A] v j →
              e ((fibreCon U χ').mk' u) = ∑ j, (f j).1 χ • (fibreCon U χ).mk' (v j) := by
  have hgen : ∀ j, IsPullback (s j) (φ j) := fun j =>
    ⟨fun f => ⟨hφ j f, fun h => by
      simpa [Function.comp_assoc] using hφ' j _ h⟩,
      fun f g h => by rw [hs]; exact congrArg (· ⊗ₜ[A] (1 : U)) (Subtype.ext h.symm)⟩
  have hex : ∀ σ ∈ Subgroup.closure (Set.range s), ∃ ψ, IsPullback σ ψ ∧
      ∀ χ, Relation.EqvGen (fun x y => ∃ j, φ j x = y) χ (ψ χ) := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨φ j, hgen j, fun χ => .rel _ _ ⟨j, rfl⟩⟩
    | one => exact ⟨_, .one, fun χ => .refl χ⟩
    | mul x y _ _ hx hy =>
      obtain ⟨ψ, h1, h2⟩ := hx
      obtain ⟨ψ', h1', h2'⟩ := hy
      exact ⟨_, h1.mul h1', fun χ => .trans _ _ _ (h2 χ) (h2' _)⟩
    | inv x _ hx =>
      obtain ⟨ψ, h1, h2⟩ := hx
      exact ⟨_, h1.inv, fun χ => .symm _ _ (by simpa using h2 (ψ.symm χ))⟩
  choose ψ hψ hψ' using fun σ : Subgroup.closure (Set.range s) => hex σ.1 σ.2
  have hu : ∀ σ ψ', IsPullback σ.1 ψ' → ψ σ = ψ' := fun σ ψ' h => (hψ σ).unique hinj h
  refine ⟨ψ, fun σ => ⟨(hψ σ).image_range, (hψ σ).1, (hψ σ).2⟩, fun j => hu _ _ (hgen j),
    fun χ χ' => ⟨?_, fun h => ?_⟩, fun σ χ χ' h => (hψ σ).exists_fibreEquiv h⟩
  · rintro ⟨σ, rfl⟩
    exact hψ' σ χ
  · induction h with
    | rel x y hxy =>
      obtain ⟨j, rfl⟩ := hxy
      exact ⟨⟨s j, Subgroup.subset_closure ⟨j, rfl⟩⟩, by rw [hu _ _ (hgen j)]⟩
    | refl x => exact ⟨1, by rw [hu 1 _ .one]; rfl⟩
    | symm x y _ ih =>
      obtain ⟨σ, rfl⟩ := ih
      exact ⟨σ⁻¹, by rw [hu σ⁻¹ _ (hψ σ).inv, Equiv.symm_apply_apply]⟩
    | trans x y z _ _ ih ih' =>
      obtain ⟨σ, rfl⟩ := ih
      obtain ⟨τ, rfl⟩ := ih'
      exact ⟨σ * τ, by rw [hu (σ * τ) _ ((hψ σ).mul (hψ τ))]; rfl⟩

end HolomorphicExtension

end Algebra

end
