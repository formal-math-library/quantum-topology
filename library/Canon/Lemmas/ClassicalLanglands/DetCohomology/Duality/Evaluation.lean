import Canon.Lemmas.ClassicalLanglands.DetCohomology.Lattice.Duality

/-!
# Chart duality from evaluation against the duality of the functions

Suppose the functions on the two charts and on the overlap are dual to the forms on them, by a
form that only depends on the product of a function and a form. Then a pair of modules on the
charts is dual to the pair of their duals with values in forms, by the form of the evaluation:
this is how the residue pairs the sections of a bundle with those of its dual twisted by the
differentials.

## Main statements

* `ClassicalLanglands.DetCohomology.Lattice.ChartDuality.exists_evaluation`.
-/

universe u v

namespace ClassicalLanglands.DetCohomology.Lattice

variable {R : Type u} [CommRing R]

/-- The powers of an automorphism semilinear over an automorphism of the functions. -/
theorem zpow_smul_eq {A M : Type v} [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] {τ : A ≃ₗ[R] A} {t : M ≃ₗ[R] M} (ht : ∀ (a : A) m, t (a • m) = τ a • m)
    (z : ℤ) (a : A) (m : M) : (t ^ z) (a • m) = (τ ^ z) a • m := by
  induction z using Int.induction_on generalizing a with
  | zero => simp
  | succ z ih =>
    rw [zpow_add, zpow_one, LinearEquiv.mul_apply, ht, ih, zpow_add, zpow_one,
      LinearEquiv.mul_apply]
  | pred z ih =>
    have h : t.symm (a • m) = τ.symm a • m :=
      t.injective (by rw [t.apply_symm_apply, ht, τ.apply_symm_apply])
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, LinearEquiv.mul_apply,
      show (t⁻¹ : M ≃ₗ[R] M) = t.symm from rfl, h, ih, zpow_add, zpow_neg_one,
      LinearEquiv.mul_apply]
    rfl

/-- The orthogonal of a chart for the evaluation form consists of the forms which are, on that
chart, forms of the chart. -/
theorem evaluation_perp_iff {A A₀ M M₀ M' N₀ W W₀ : Type v} [CommRing A] [Algebra R A]
    [CommRing A₀] [Algebra R A₀] {i₀ : A₀ →ₐ[R] A} [AddCommGroup M] [Module R M] [Module A M]
    [AddCommGroup M₀] [Module R M₀] [Module A₀ M₀] [AddCommGroup M'] [Module R M'] [Module A M']
    [AddCommGroup N₀] [Module R N₀] [Module A₀ N₀] [AddCommGroup W] [Module R W] [Module A W]
    [AddCommGroup W₀] [Module R W₀] [Module A₀ W₀] {β : A →ₗ[R] W →ₗ[R] R} {ι : M₀ →ₗ[R] M}
    {j : N₀ →ₗ[R] M'} {w₀ : W₀ →ₗ[R] W} {ev : M →ₗ[A] M' →ₗ[A] W}
    {ev₀ : M₀ →ₗ[A₀] N₀ →ₗ[A₀] W₀}
    (hperp : ∀ w, (∀ a, β (i₀ a) w = 0) ↔ w ∈ LinearMap.range w₀)
    (hβ : ∀ a w, β a w = β 1 (a • w)) (hw₀ : ∀ a w, w₀ (a • w) = i₀ a • w₀ w)
    (hw₀inj : Function.Injective w₀) (hι : ∀ a p, ι (a • p) = i₀ a • ι p)
    (hgen : ∀ m, ∃ u : Aˣ, (u : A) • m ∈ LinearMap.range ι)
    (hev : Function.Bijective ev.flip) (hev₀ : Function.Surjective ev₀.flip)
    (hj : ∀ p n, ev (ι p) (j n) = w₀ (ev₀ p n)) (n : M') :
    (∀ p, β 1 (ev (ι p) n) = 0) ↔ n ∈ LinearMap.range j := by
  constructor
  · intro hn
    have hmem : ∀ p, ∃ x, w₀ x = ev (ι p) n := fun p => (hperp _).1 fun a => by
      have := hn (a • p)
      rw [hι, LinearMap.map_smul, LinearMap.smul_apply, ← hβ] at this
      exact this
    choose φ hφ using hmem
    let L : M₀ →ₗ[A₀] W₀ :=
      { toFun := φ
        map_add' := fun p q => hw₀inj <| by
          simp only [map_add, hφ, LinearMap.add_apply]
        map_smul' := fun a p => hw₀inj <| by
          simp only [RingHom.id_apply, hw₀, hφ, hι, LinearMap.map_smul, LinearMap.smul_apply] }
    obtain ⟨n₀, hn₀⟩ := hev₀ L
    refine ⟨n₀, hev.1 (LinearMap.ext fun m => ?_)⟩
    obtain ⟨u, p, hp⟩ := hgen m
    refine u.isUnit.smul_left_cancel.1 ?_
    rw [LinearMap.flip_apply, LinearMap.flip_apply, ← LinearMap.smul_apply,
      ← LinearMap.map_smul, ← LinearMap.smul_apply, ← LinearMap.map_smul, ← hp, hj,
      show ev₀ p n₀ = φ p from LinearMap.congr_fun hn₀ p, hφ]
  · rintro ⟨n₀, rfl⟩ p
    rw [hj]
    simpa using (hperp _).2 ⟨_, rfl⟩ (1 : A₀)

/-- The map to the duals of a chart is injective when evaluation is. -/
theorem evaluation_injective {A A₀ M M₀ M' N₀ W W₀ : Type v} [CommRing A]
    [CommRing A₀] [AddCommGroup M] [Module R M] [Module A M]
    [AddCommGroup M₀] [Module R M₀] [Module A₀ M₀] [AddCommGroup M'] [Module R M'] [Module A M']
    [AddCommGroup N₀] [Module R N₀] [Module A₀ N₀] [AddCommGroup W] [Module R W] [Module A W]
    [AddCommGroup W₀] [Module R W₀] [Module A₀ W₀] {ι : M₀ →ₗ[R] M}
    {j : N₀ →ₗ[R] M'} {w₀ : W₀ →ₗ[R] W} {ev : M →ₗ[A] M' →ₗ[A] W}
    {ev₀ : M₀ →ₗ[A₀] N₀ →ₗ[A₀] W₀} (hw₀inj : Function.Injective w₀)
    (hev₀ : Function.Injective ev₀.flip) (hj : ∀ p n, ev (ι p) (j n) = w₀ (ev₀ p n)) :
    Function.Injective j := fun n n' e =>
  hev₀ (LinearMap.ext fun p => hw₀inj <| by
    rw [LinearMap.flip_apply, LinearMap.flip_apply, ← hj, ← hj, e])

/-- **Duality by evaluation.**  If functions are dual to forms by `P`, whose form depends only on
the product, then modules are dual to their duals with values in forms, by the evaluation. -/
theorem ChartDuality.exists_evaluation {A A₀ A₁ M M' M₀ M₁ N₀ N₁ W W₀ W₁ : Type v} [CommRing A]
    [Algebra R A] [CommRing A₀] [Algebra R A₀] [CommRing A₁] [Algebra R A₁]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
    [AddCommGroup M₀] [Module R M₀] [Module A₀ M₀] [AddCommGroup M₁] [Module R M₁] [Module A₁ M₁]
    [AddCommGroup N₀] [Module R N₀] [Module A₀ N₀] [AddCommGroup N₁] [Module R N₁] [Module A₁ N₁]
    [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]
    [AddCommGroup W₀] [Module R W₀] [Module A₀ W₀] [AddCommGroup W₁] [Module R W₁] [Module A₁ W₁]
    {i₀ : A₀ →ₐ[R] A} {i₁ : A₁ →ₐ[R] A} {τ : A ≃ₗ[R] A} {t : M ≃ₗ[R] M}
    {w₀ : W₀ →ₗ[R] W} {w₁ : W₁ →ₗ[R] W}
    (P : ChartDuality τ i₀.toLinearMap i₁.toLinearMap w₀ w₁)
    (hP : ∀ a w, P.B a w = P.B 1 (a • w))
    (hw₀ : ∀ a w, w₀ (a • w) = i₀ a • w₀ w) (hw₁ : ∀ a w, w₁ (a • w) = i₁ a • w₁ w)
    {ι : M₀ →ₗ[R] M} {ι' : M₁ →ₗ[R] M} {j : N₀ →ₗ[R] M'} {j' : N₁ →ₗ[R] M'}
    (hι : ∀ a p, ι (a • p) = i₀ a • ι p) (hι' : ∀ a p, ι' (a • p) = i₁ a • ι' p)
    (hgen₀ : ∀ m, ∃ u : Aˣ, (u : A) • m ∈ LinearMap.range ι)
    (hgen₁ : ∀ m, ∃ u : Aˣ, (u : A) • m ∈ LinearMap.range ι')
    (ht : ∀ (a : A) m, t (a • m) = τ a • m)
    (ev : M →ₗ[A] M' →ₗ[A] W) (ev₀ : M₀ →ₗ[A₀] N₀ →ₗ[A₀] W₀) (ev₁ : M₁ →ₗ[A₁] N₁ →ₗ[A₁] W₁)
    (hev : Function.Bijective ev.flip) (hev₀ : Function.Bijective ev₀.flip)
    (hev₁ : Function.Bijective ev₁.flip)
    (hj : ∀ p n, ev (ι p) (j n) = w₀ (ev₀ p n))
    (hj' : ∀ p n, ev (ι' p) (j' n) = w₁ (ev₁ p n)) :
    ∃ Q : ChartDuality t ι ι' j j', ∀ m n, Q.B m n = P.B 1 (ev m n) := by
  let B : M →ₗ[R] M' →ₗ[R] R := LinearMap.mk₂ R (fun m n => P.B 1 (ev m n))
    (fun m m' n => by rw [map_add, LinearMap.add_apply, map_add])
    (fun c m n => by rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, map_smul])
    (fun m n n' => by rw [map_add, map_add])
    (fun c m n => by rw [LinearMap.map_smul_of_tower, map_smul])
  have hsmul : ∀ (a : A) m n, B (a • m) n = P.B a (ev m n) := fun a m n => by
    show P.B 1 (ev (a • m) n) = _
    rw [LinearMap.map_smul, LinearMap.smul_apply, ← hP]
  refine ⟨⟨B, fun n m => ?_, fun n hn => ?_, fun f hf => ?_,
    evaluation_perp_iff P.perp₀ hP hw₀ P.injective₀ hι hgen₀ hev hev₀.2 hj,
    evaluation_perp_iff P.perp₁ hP hw₁ P.injective₁ hι' hgen₁ hev hev₁.2 hj',
    evaluation_injective P.injective₀ hev₀.1 hj, evaluation_injective P.injective₁ hev₁.1 hj'⟩,
    fun m n => rfl⟩
  · obtain ⟨N, hN⟩ := P.bounded (ev m n) 1
    refine ⟨N, fun i hi => ?_⟩
    rw [LinearMap.flip_apply, ← one_smul A m, zpow_smul_eq ht, hsmul]
    exact hN i hi
  · refine hev.1 (LinearMap.ext fun m => ?_)
    rw [LinearMap.flip_apply, map_zero, LinearMap.zero_apply]
    exact P.nondegenerate _ fun a => by rw [← hsmul, hn]
  · have hrep : ∀ m, ∃ w, ∀ a : A, f (a • m) = P.B a w := fun m => by
      refine P.exists_rep (f.comp ((LinearMap.toSpanSingleton A M m).restrictScalars R))
        fun a => ?_
      obtain ⟨N, hN⟩ := hf (a • m)
      refine ⟨N, fun i hi => ?_⟩
      have := hN i hi
      rw [zpow_smul_eq ht] at this
      exact this
    choose w hw using hrep
    have huniq : ∀ {w w' : W}, (∀ a, P.B a w = P.B a w') → w = w' := fun h =>
      sub_eq_zero.1 (P.nondegenerate _ fun a => by rw [map_sub, h, sub_self])
    let L : M →ₗ[A] W :=
      { toFun := w
        map_add' := fun m m' => huniq fun a => by
          rw [← hw, smul_add, map_add, map_add, hw, hw]
        map_smul' := fun c m => huniq fun a => by
          rw [RingHom.id_apply, ← hw, smul_smul, hw, hP (a * c), mul_smul, ← hP] }
    obtain ⟨n, hn⟩ := hev.2 L
    refine ⟨n, fun m => ?_⟩
    show f m = P.B 1 (ev m n)
    rw [show ev m n = w m from LinearMap.congr_fun hn m, ← hw, one_smul]

end ClassicalLanglands.DetCohomology.Lattice
