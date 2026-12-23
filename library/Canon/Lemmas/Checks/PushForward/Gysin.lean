/-
Push-forward along maps of the Deligne–Mumford spaces is the Gysin map.
-/
import Canon.Lemmas.Checks.PushForward.Cap
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.FamilyAtlases

/-!
# Push-forward by Poincaré duality

The integral of Deligne–Mumford data is evaluation on a cycle, up to a factor.  Hence the cap
product with this cycle identifies cohomology with homology, and the push-forward of classes along a
map `f`, which is given by the projection formula, is the Gysin map: the one that corresponds to
`f_*` on homology.

## Main results

* `Checks.PushForward.exists_poincareDuality`: the duality.
* `Checks.PushForward.isPushforward_iff_eq_gysin`, for homogeneous classes.
* `Checks.PushForward.exists_isPushforward_iff_eq`, for all classes.
-/

open CategoryTheory AlgebraicTopology StableMappingClass.Moduli ModuliIntersectionData

universe u

noncomputable section

namespace Checks.PushForward

/-- Homology classes are separated by cohomology classes. -/
theorem eq_of_kronecker_eq {X : Type u} [TopologicalSpace X] {j : ℕ}
    {y y' : ((singularHomologyFunctor (ModuleCat.{u} ℂ) j).obj
      (ModuleCat.of ℂ (ULift.{u} ℂ))).obj (TopCat.of X)}
    (h : ∀ c, singularCohomologyB.kronecker ℂ X ℂ j c y =
      singularCohomologyB.kronecker ℂ X ℂ j c y') : y = y' := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun L => ?_)
  obtain ⟨c, rfl⟩ := singularCohomologyB.kronecker_surjective_of_field ℂ X ℂ j L
  rw [map_sub, h, sub_self]

variable {M : ModuliIntersectionData.{1}} {g n : ℕ}

/-- **The integral of Deligne–Mumford data is evaluation on a cycle**, up to a factor. -/
theorem exists_integral_eq_smul_evalCycle (hM : M.IsDeligneMumford) (hs : 2 < 2 * g + n) :
    ∃ (r : ℂ) (z : singularChain (M.space g n) (2 * (3 * g + n - 3)))
      (hz : singularChainBoundary _ _ z = 0), M.integral g n = r • evalCycle z hz := by
  obtain ⟨e₀, -⟩ := id hM
  have := fun g n => StableMappingClass.Recon.compactSpace_space hM g n
  have := fun g n => (t2Space g n)
  have := fun g n => (e₀ g n).symm.t2Space
  obtain ⟨e, -, ⟨A⟩⟩ := StableMappingClass.Recon.exists_familyAtlases M hM
  exact ⟨_, _, _, (A.integral_eq g n hs).symm⟩

/-- A product of homogeneous classes has integral zero unless its degree is the dimension. -/
theorem integral_mul_of_ne (hM : M.IsDeligneMumford) (hs : 2 < 2 * g + n) {k j : ℕ}
    (hk : k + j ≠ 2 * (3 * g + n - 3)) (a : singularCohomologyB ℂ (M.space g n) ℂ k)
    (c : singularCohomologyB ℂ (M.space g n) ℂ j) :
    M.integral g n (ComplexCohomology.of k a * ComplexCohomology.of j c) = 0 := by
  obtain ⟨r, z, hz, h⟩ := exists_integral_eq_smul_evalCycle hM hs
  rw [h, LinearMap.smul_apply, evalCycle_mul_of_ne z hz hk, smul_zero]

/-- In the integral of a product with a homogeneous class only the component of complementary
degree counts. -/
theorem integral_mul_of (hM : M.IsDeligneMumford) (hs : 2 < 2 * g + n) {k j : ℕ}
    (hk : k + j = 2 * (3 * g + n - 3)) (x : ComplexCohomology (M.space g n))
    (c : singularCohomologyB ℂ (M.space g n) ℂ j) :
    M.integral g n (x * ComplexCohomology.of j c) = M.integral g n (ComplexCohomology.of k
      (DirectSum.component ℂ ℕ (fun i => singularCohomologyB ℂ (M.space g n) ℂ i) k x) *
        ComplexCohomology.of j c) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | of i a =>
    rw [← DirectSum.lof_eq_of ℂ]
    by_cases hi : i = k
    · subst hi
      rw [DirectSum.component.lof_self]
    · rw [DirectSum.component.of, dif_neg hi, map_zero, zero_mul, map_zero]
      exact integral_mul_of_ne hM hs (by omega) a c

/-- **Poincaré duality** on the Deligne–Mumford spaces. -/
theorem exists_poincareDuality (hM : M.IsDeligneMumford) (hs : 2 < 2 * g + n) {k j : ℕ}
    (hk : k + j = 2 * (3 * g + n - 3)) :
    ∃ D : singularCohomologyB ℂ (M.space g n) ℂ k ≃ₗ[ℂ]
        ((singularHomologyFunctor (ModuleCat.{1} ℂ) j).obj (ModuleCat.of ℂ (ULift.{1} ℂ))).obj
          (TopCat.of (M.space g n)),
      ∀ a c, singularCohomologyB.kronecker ℂ (M.space g n) ℂ j c (D a) =
        M.integral g n (ComplexCohomology.of k a * ComplexCohomology.of j c) := by
  obtain ⟨r, z, hz, hI⟩ := exists_integral_eq_smul_evalCycle hM hs
  have h1 : ∀ a : singularCohomologyB ℂ (M.space g n) ℂ k,
      ∃ y : ((singularHomologyFunctor (ModuleCat.{1} ℂ) j).obj
        (ModuleCat.of ℂ (ULift.{1} ℂ))).obj (TopCat.of (M.space g n)), ∀ c,
        singularCohomologyB.kronecker ℂ (M.space g n) ℂ j c y =
          M.integral g n (ComplexCohomology.of k a * ComplexCohomology.of j c) := fun a => by
    obtain ⟨y, hy⟩ := exists_kronecker_eq_evalCycle_mul hk hz a
    exact ⟨r • y, fun c => by rw [map_smul, hy, hI, LinearMap.smul_apply]⟩
  choose D hD using h1
  refine ⟨LinearEquiv.ofBijective ⟨⟨D, fun a b => eq_of_kronecker_eq fun c => ?_⟩,
    fun r a => eq_of_kronecker_eq fun c => ?_⟩ ⟨?_, fun y => ?_⟩, hD⟩
  · rw [map_add, hD, hD, hD, map_add, add_mul, map_add]
  · rw [map_smul, hD, hD, map_smul, smul_mul_assoc, map_smul, RingHom.id_apply]
  · refine (injective_iff_map_eq_zero _).2 fun a (ha : D a = 0) => ?_
    refine DirectSum.of_injective (β := fun i => singularCohomologyB ℂ (M.space g n) ℂ i) k
      ((StableMappingClass.Recon.eq_zero_of_integral_mul hM hs fun x => ?_).trans (map_zero _).symm)
    induction x using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
    | of i c =>
      by_cases hi : i = j
      · subst hi
        exact (hD a c).symm.trans (by rw [ha, map_zero])
      · exact integral_mul_of_ne hM hs (by omega) a c
  · obtain ⟨b, hb⟩ := StableMappingClass.Recon.exists_isPushforward_space hM hs
      (ContinuousMap.id (M.space g n)) (((LinearMap.applyₗ y).comp
        (singularCohomologyB.kronecker ℂ (M.space g n) ℂ j)).comp
          (DirectSum.component ℂ ℕ (fun i => singularCohomologyB ℂ (M.space g n) ℂ i) j)) 1
    refine ⟨DirectSum.component ℂ ℕ (fun i => singularCohomologyB ℂ (M.space g n) ℂ i) k b,
      eq_of_kronecker_eq fun c => (hD _ c).trans ?_⟩
    rw [← integral_mul_of hM hs hk, hb, one_mul, ComplexCohomology.pullback,
      singularCohomologyRingMap_id]
    exact congrArg (fun x => singularCohomologyB.kronecker ℂ (M.space g n) ℂ j x y)
      (DirectSum.component.lof_self ℂ j c)

/-- **Push-forward on the Deligne–Mumford spaces is the Gysin map** `D⁻¹ ∘ f_* ∘ D`, where `D` is
Poincaré duality between cohomology and homology: the class `D a` is the one on which a class `c`
takes the value `∫ a ∪ c`. -/
theorem isPushforward_iff_eq_gysin (hM : M.IsDeligneMumford) (hs : 2 < 2 * g + n) {g' n' : ℕ}
    (hs' : 2 < 2 * g' + n') (f : C(M.space g n, M.space g' n')) {k l j : ℕ}
    (hk : k + j = 2 * (3 * g + n - 3)) (hl : l + j = 2 * (3 * g' + n' - 3)) :
    ∃ (D : singularCohomologyB ℂ (M.space g n) ℂ k ≃ₗ[ℂ]
        ((singularHomologyFunctor (ModuleCat.{1} ℂ) j).obj (ModuleCat.of ℂ (ULift.{1} ℂ))).obj
          (TopCat.of (M.space g n)))
      (D' : singularCohomologyB ℂ (M.space g' n') ℂ l ≃ₗ[ℂ]
        ((singularHomologyFunctor (ModuleCat.{1} ℂ) j).obj (ModuleCat.of ℂ (ULift.{1} ℂ))).obj
          (TopCat.of (M.space g' n'))),
      (∀ a c, singularCohomologyB.kronecker ℂ (M.space g n) ℂ j c (D a) =
        M.integral g n (ComplexCohomology.of k a * ComplexCohomology.of j c)) ∧
      (∀ b c, singularCohomologyB.kronecker ℂ (M.space g' n') ℂ j c (D' b) =
        M.integral g' n' (ComplexCohomology.of l b * ComplexCohomology.of j c)) ∧
      ∀ a b, IsPushforward f (M.integral g n) (M.integral g' n') (ComplexCohomology.of k a)
          (ComplexCohomology.of l b) ↔
        b = D'.symm ((((singularHomologyFunctor (ModuleCat.{1} ℂ) j).obj
          (ModuleCat.of ℂ (ULift.{1} ℂ))).map (TopCat.ofHom f)).hom (D a)) := by
  obtain ⟨D, hD⟩ := exists_poincareDuality hM hs hk
  obtain ⟨D', hD'⟩ := exists_poincareDuality hM hs' hl
  refine ⟨D, D', hD, hD', fun a b => ?_⟩
  rw [LinearEquiv.eq_symm_apply]
  constructor
  · intro h
    refine eq_of_kronecker_eq fun c => ?_
    rw [hD', h, ← singularCohomologyB.kronecker_map, hD]
    exact congrArg (fun x => M.integral g n (ComplexCohomology.of k a * x))
      (singularCohomologyRingMap_of ℂ f j c)
  · intro h x
    induction x using DirectSum.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, map_add, hx, hy]
    | of i c =>
      have hf := congrArg (fun x => M.integral g n (ComplexCohomology.of k a * x))
        (singularCohomologyRingMap_of ℂ f i c)
      refine Eq.trans ?_ hf.symm
      by_cases hi : i = j
      · subst hi
        refine (hD' b c).symm.trans ?_
        rw [h, ← singularCohomologyB.kronecker_map, hD]
        rfl
      · exact (integral_mul_of_ne hM hs' (by omega) b c).trans
          (integral_mul_of_ne hM hs (by omega) a _).symm

/-- Above the dimension there is no cohomology. -/
theorem eq_zero_of_lt (hM : M.IsDeligneMumford) (hs : 2 < 2 * g + n) {i : ℕ}
    (hi : 2 * (3 * g + n - 3) < i) (c : singularCohomologyB ℂ (M.space g n) ℂ i) : c = 0 := by
  refine DirectSum.of_injective (β := fun i => singularCohomologyB ℂ (M.space g n) ℂ i) i
    ((StableMappingClass.Recon.eq_zero_of_integral_mul hM hs fun x => ?_).trans (map_zero _).symm)
  induction x using DirectSum.induction_on with
  | zero => rw [mul_zero, map_zero]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | of j b => exact integral_mul_of_ne hM hs (by omega) c b

/-- **Push-forward of all classes.**  Along a map of Deligne–Mumford spaces every class has exactly
one push-forward.  It depends linearly on the class; on a class of degree `k` it is the Gysin map,
and it vanishes when the dimension leaves no degree for it. -/
theorem exists_isPushforward_iff_eq (hM : M.IsDeligneMumford) (hs : 2 < 2 * g + n) {g' n' : ℕ}
    (hs' : 2 < 2 * g' + n') (f : C(M.space g n, M.space g' n')) :
    ∃ F : ComplexCohomology (M.space g n) →ₗ[ℂ] ComplexCohomology (M.space g' n'),
      (∀ α β, IsPushforward f (M.integral g n) (M.integral g' n') α β ↔ β = F α) ∧
      (∀ k a, k + 2 * (3 * g' + n' - 3) < 2 * (3 * g + n - 3) → F (ComplexCohomology.of k a) = 0) ∧
      ∀ {k l j : ℕ}, k + j = 2 * (3 * g + n - 3) → l + j = 2 * (3 * g' + n' - 3) →
        ∃ (D : singularCohomologyB ℂ (M.space g n) ℂ k ≃ₗ[ℂ]
            ((singularHomologyFunctor (ModuleCat.{1} ℂ) j).obj (ModuleCat.of ℂ (ULift.{1} ℂ))).obj
              (TopCat.of (M.space g n)))
          (D' : singularCohomologyB ℂ (M.space g' n') ℂ l ≃ₗ[ℂ]
            ((singularHomologyFunctor (ModuleCat.{1} ℂ) j).obj (ModuleCat.of ℂ (ULift.{1} ℂ))).obj
              (TopCat.of (M.space g' n'))),
          (∀ a c, singularCohomologyB.kronecker ℂ (M.space g n) ℂ j c (D a) =
            M.integral g n (ComplexCohomology.of k a * ComplexCohomology.of j c)) ∧
          (∀ b c, singularCohomologyB.kronecker ℂ (M.space g' n') ℂ j c (D' b) =
            M.integral g' n' (ComplexCohomology.of l b * ComplexCohomology.of j c)) ∧
          ∀ a, F (ComplexCohomology.of k a) = ComplexCohomology.of l
            (D'.symm ((((singularHomologyFunctor (ModuleCat.{1} ℂ) j).obj
              (ModuleCat.of ℂ (ULift.{1} ℂ))).map (TopCat.ofHom f)).hom (D a))) := by
  have huniq : ∀ {α β β'}, IsPushforward f (M.integral g n) (M.integral g' n') α β →
      IsPushforward f (M.integral g n) (M.integral g' n') α β' → β = β' := fun hβ hβ' =>
    sub_eq_zero.1 (StableMappingClass.Recon.eq_zero_of_integral_mul hM hs' fun γ => by
      rw [sub_mul, map_sub, hβ, hβ', sub_self])
  choose F hF using StableMappingClass.Recon.exists_isPushforward_space hM hs' f (M.integral g n)
  refine ⟨{ toFun := F
            map_add' := fun α β => huniq (hF _) fun γ => ?_
            map_smul' := fun c α => huniq (hF _) fun γ => ?_ },
    fun α β => ⟨fun h => huniq h (hF α), fun h => h ▸ hF α⟩, fun k a hk => ?_, fun hk hl => ?_⟩
  · rw [add_mul, map_add, hF, hF, add_mul, map_add]
  · rw [RingHom.id_apply, smul_mul_assoc, map_smul, hF, smul_mul_assoc, map_smul]
  · refine huniq (hF _) fun γ => ?_
    rw [zero_mul, map_zero]
    induction γ using DirectSum.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | add x y hx hy => rw [map_add, mul_add, map_add, ← hx, ← hy, add_zero]
    | of i c =>
      refine Eq.trans ?_ (congrArg (fun x => M.integral g n (ComplexCohomology.of k a * x))
        (singularCohomologyRingMap_of ℂ f i c)).symm
      by_cases hi : k + i = 2 * (3 * g + n - 3)
      · have hc : c = 0 := eq_zero_of_lt hM hs' (by omega) c
        simp only [hc, map_zero, mul_zero]
      · exact (integral_mul_of_ne hM hs hi a _).symm
  · obtain ⟨D, D', hD, hD', h⟩ := isPushforward_iff_eq_gysin hM hs hs' f hk hl
    exact ⟨D, D', hD, hD', fun a => huniq (hF _) ((h a _).2 rfl)⟩

end Checks.PushForward
