import Canon.Lemmas.ComplementaryLemmas.RegularLisse.Functions
import Canon.Lemmas.SatakeTheory.ModuleNotions.ExponentialModule

/-!
# The exponential connection is not regular

For a function `f` on a smooth scheme over a field of characteristic zero, the functions with the
connection `d + df` are an integrable connection. Along an arc on which `f` has a pole no lattice is
stable under the operator `t d/dt` of the connection (`not_exists_lattice`).
-/

universe u v

noncomputable section

namespace ComplementaryLemmas.RegularLisse

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TensorProduct
open SatakeTheory (exponentialModule exponentialConnection operatorSMul_exponentialModule)
open scoped LaurentSeries PowerSeries

section Lattice

variable {K : Type v} [Field K]

/-- The elements of a lattice have bounded poles. -/
theorem exists_bound {Λ : Submodule K⟦X⟧ K⸨X⸩} (h : Λ.FG) :
    ∃ N : ℤ, ∀ g ∈ Λ, ∀ n, g.coeff n ≠ 0 → N ≤ n := by
  obtain ⟨S, rfl⟩ := h
  obtain ⟨N, hN⟩ := (S.image HahnSeries.order).bddBelow
  refine ⟨N, fun g hg => ?_⟩
  induction hg using Submodule.span_induction with
  | mem g hg =>
    exact fun n hn => le_trans (hN (Finset.mem_image_of_mem _ hg))
      (HahnSeries.order_le_of_coeff_ne_zero hn)
  | zero => exact fun n hn => absurd rfl hn
  | add g g' _ _ hg hg' =>
    intro n hn
    by_cases h : g.coeff n = 0
    · exact hg' n fun h' => hn (by rw [HahnSeries.coeff_add, h, h', add_zero])
    · exact hg n h
  | smul p g _ hg =>
    intro n hn
    have h1 : (p • g).coeff n = ((p : K⸨X⸩) * g).coeff n := rfl
    rw [h1, HahnSeries.coeff_mul] at hn
    obtain ⟨ij, hij, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hi, hj, h2⟩ := Finset.mem_antidiagonal.1 hij
    have hi' : 0 ≤ ij.1 := by
      by_contra! h
      exact hi ((PowerSeries.coeff_coe p ij.1).trans (if_pos h))
    linarith [hg _ hj]

/-- No lattice is stable under `t d/dt + t dF/dt` when `F` has a pole. -/
theorem not_stable [CharZero K] {F : K⸨X⸩} (hF : F.order < 0) {Λ : Submodule K⟦X⟧ K⸨X⸩}
    (h : Λ.FG) (h0 : Λ ≠ ⊥) : ∃ g ∈ Λ, euler g + g * euler F ∉ Λ := by
  by_contra! hΛ
  obtain ⟨b, hb⟩ := exists_bound h
  obtain ⟨g₀, hg₀, h1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨N, ⟨g, hg, hgN⟩, hN⟩ := Int.exists_least_of_bdd (P := fun n => ∃ g ∈ Λ, g.coeff n ≠ 0)
    ⟨b, fun n ⟨g, hg, hn⟩ => hb g hg n hn⟩ ⟨_, g₀, hg₀, HahnSeries.coeff_order_eq_zero.not.2 h1⟩
  have hg0 : g ≠ 0 := fun h => hgN (by rw [h]; rfl)
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hF.ne HahnSeries.order_zero
  have hord : g.order = N := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hgN)
    (hN _ ⟨g, hg, HahnSeries.coeff_order_eq_zero.not.2 hg0⟩)
  have h2 : (euler F).coeff F.order ≠ 0 := by
    rw [coeff_euler]
    exact mul_ne_zero (Int.cast_ne_zero.2 hF.ne) (HahnSeries.coeff_order_eq_zero.not.2 hF0)
  have h3 : euler F ≠ 0 := fun h => h2 (by rw [h]; rfl)
  have hordF : (euler F).order = F.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h2)
      (HahnSeries.order_le_of_coeff_ne_zero fun h => HahnSeries.coeff_order_eq_zero.not.2 h3 ?_)
    rw [coeff_euler, h, mul_zero]
  have h4 : (euler g + g * euler F).coeff (g.order + (euler F).order) ≠ 0 := by
    rw [HahnSeries.coeff_add, coeff_euler, HahnSeries.coeff_eq_zero_of_lt_order (by linarith),
      mul_zero, zero_add, HahnSeries.coeff_mul_order_add_order]
    exact mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hg0) (HahnSeries.leadingCoeff_ne_zero.2 h3)
  linarith [hN _ ⟨_, hΛ g hg, h4⟩]

end Lattice

attribute [local instance] sectionsAlgebra sectionsModule

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (f : Γ(X.left, ⊤)) (U : X.left.Opens)

/-- The functions with the connection `d + df` are an integrable connection. -/
theorem isIntegrableConnection_exponentialModule :
    IsIntegrableConnection (exponentialModule f) := by
  refine Scheme.Modules.IsLocallyFreeOfRank.isVectorBundle (n := 1)
    (Scheme.Modules.isLocallyFreeOfRank_of_frames fun _ =>
      ⟨⊤, fun _ => (1 : Γ(X.left, ⊤)), trivial, fun W hW => ?_⟩)
  have e (c : Fin 1 → Γ(X.left, W)) : (exponentialConnection f).act (mulOn X W (c 0))
      (restrictSections X hW 1 : Γ(X.left, W)) = c 0 := by
    refine ((exponentialConnection f).act_mulOn (c 0) (restrictSections X hW 1)).trans ?_
    change restrictSections X le_rfl (c 0) * restrictSections X hW 1 = c 0
    rw [restrictSections_self, map_one, mul_one]
  refine Function.bijective_iff_has_inverse.2 ⟨fun (a : Γ(X.left, W)) _ => a,
    fun c => funext fun i => (Fin.sum_univ_one _).trans ((e c).trans ?_),
    fun (a : Γ(X.left, W)) => (Fin.sum_univ_one _).trans (e fun _ => a)⟩
  rw [Subsingleton.elim i 0]

/-- The functions on `U` as the sections of the exponential module. -/
def exponentialEquiv : DSections (exponentialModule f) U ≃ₗ[Γ(X.left, U)] Γ(X.left, U) where
  __ := Equiv.refl Γ(X.left, U)
  map_add' _ _ := rfl
  map_smul' a (b : Γ(X.left, U)) := ((exponentialConnection f).act_mulOn a b).trans
    (congrArg (· * b) (restrictSections_self X U a))

/-- The derivative of the function `1` is `df`. -/
theorem representsDerivative_one : RepresentsDerivative (exponentialModule f) U
    ((exponentialEquiv f U).symm 1) (fun _ : Fin 1 => restrictSections X le_top f)
      fun _ => (exponentialEquiv f U).symm 1 := by
  intro U' h v hv
  have h1 : restrictDSection (exponentialModule f) h ((exponentialEquiv f U).symm 1) =
      (1 : Γ(X.left, U')) := map_one (restrictSections X h)
  have hv1 : v.1 ⟨U', le_rfl⟩ 1 = 0 := by
    have h2 := hv ⟨U', le_rfl⟩ 1 1
    rw [mul_one, one_mul] at h2
    exact left_eq_add.1 h2
  rw [Fin.sum_univ_one, h1]
  refine (operatorSMul_exponentialModule f hv 1).trans ?_
  rw [hv1, zero_add, restrictSections_restrictSections]
  exact (congrArg (· * (1 : Γ(X.left, U'))) (restrictSections_self X U' _)).symm.trans
    ((exponentialConnection f).act_mulOn _ (1 : Γ(X.left, U'))).symm

/-- **The exponential connection is not regular** along an arc on which the function has a pole. -/
theorem not_exists_lattice {K : Type v} [Field K] [Algebra k K] (φ : Γ(X.left, U) →ₐ[k] K⸨X⸩)
    (hφ : (φ (restrictSections X le_top f)).order < 0) :
    letI := φ.toRingHom.toAlgebra
    ¬ ∃ (θ : K⸨X⸩ ⊗[Γ(X.left, U)] DSections (exponentialModule f) U →+
        K⸨X⸩ ⊗[Γ(X.left, U)] DSections (exponentialModule f) U)
      (Λ : Submodule K⟦X⟧ (K⸨X⸩ ⊗[Γ(X.left, U)] DSections (exponentialModule f) U)),
      (∀ (g : K⸨X⸩) v, θ (g • v) = euler g • v + g • θ v) ∧
      (∀ m (r : ℕ) (a : Fin r → Γ(X.left, U)) n,
        RepresentsDerivative (exponentialModule f) U m a n →
          θ (1 ⊗ₜ m) = ∑ i, euler (φ (a i)) ⊗ₜ n i) ∧
      Λ.FG ∧ Submodule.span K⸨X⸩
        (Λ : Set (K⸨X⸩ ⊗[Γ(X.left, U)] DSections (exponentialModule f) U)) = ⊤ ∧
      ∀ v ∈ Λ, θ v ∈ Λ := by
  let := φ.toRingHom.toAlgebra
  rintro ⟨θ, Λ, h1, h2, h3, h4, h5⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let e : K⸨X⸩ ⊗[Γ(X.left, U)] DSections (exponentialModule f) U ≃ₗ[K⸨X⸩] K⸨X⸩ :=
    TensorProduct.AlgebraTensorModule.congr (.refl K⸨X⸩ K⸨X⸩) (exponentialEquiv f U) ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid Γ(X.left, U) K⸨X⸩ K⸨X⸩
  have he (g : K⸨X⸩) (m : DSections (exponentialModule f) U) :
      e (g ⊗ₜ m) = φ (exponentialEquiv f U m) * g := rfl
  let F : K⸨X⸩ := φ (restrictSections X le_top f)
  have hθ (v) : e (θ v) = euler (e v) + e v * euler F := by
    have h6 : v = e v • (1 ⊗ₜ (exponentialEquiv f U).symm 1) := e.injective (by
      rw [e.map_smul, he, LinearEquiv.apply_symm_apply, map_one, mul_one, smul_eq_mul, mul_one])
    have h7 := h2 _ 1 _ _ (representsDerivative_one f U)
    rw [Fin.sum_univ_one] at h7
    conv_lhs => rw [h6, h1, h7]
    rw [map_add, e.map_smul, e.map_smul, he, he, LinearEquiv.apply_symm_apply, map_one, mul_one,
      one_mul, smul_eq_mul, smul_eq_mul, mul_one]
  have h0 : Λ.map (e.toLinearMap.restrictScalars K⟦X⟧) ≠ ⊥ := fun h => by
    have h8 : (⊤ : Submodule K⸨X⸩ _) ≤ ⊥ := h4 ▸ Submodule.span_le.2 fun v hv =>
      e.injective (((Submodule.mem_bot _).1 (h ▸ Submodule.mem_map_of_mem hv)).trans
        e.map_zero.symm)
    have h9 : e.symm 1 = 0 := (Submodule.mem_bot _).1 (h8 Submodule.mem_top)
    exact one_ne_zero (e.symm.injective (h9.trans e.symm.map_zero.symm))
  obtain ⟨_, ⟨v, hv, rfl⟩, hg⟩ := not_stable (F := F) hφ (h3.map _) h0
  exact hg ⟨θ v, h5 v hv, hθ v⟩

section Line

variable (k : Type u) [Field k]

/-- The affine line. -/
abbrev line : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))))

instance : Smooth (line k).hom := by
  change Smooth (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom]
  exact RingHom.smooth_algebraMap.2 {}

/-- The functions on the affine line. -/
def functionsOnLine : MvPolynomial (Fin 1) k ≃ₐ[k] Γ((line k).left, ⊤) :=
  .ofRingEquiv (f := (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (Fin 1) k))).symm.commRingCatIsoToRingEquiv)
    fun r => (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))) r :)

/-- On the arc `x = 1 / t` in the affine line the coordinate `x` has a pole. -/
theorem exists_order_neg : ∃ φ : Γ((line k).left, ⊤) →ₐ[k] k⸨X⸩,
    (φ (restrictSections (line k) le_top (functionsOnLine k (MvPolynomial.X 0)))).order < 0 := by
  refine ⟨(MvPolynomial.aeval fun _ => HahnSeries.single (-1) (1 : k)).comp
    (functionsOnLine k).symm.toAlgHom, ?_⟩
  have h : MvPolynomial.aeval (fun _ => HahnSeries.single (-1) (1 : k))
      ((functionsOnLine k).symm (functionsOnLine k (MvPolynomial.X 0))) =
        (HahnSeries.single (-1) 1 : k⸨X⸩) := by
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]
  rw [restrictSections_self]
  refine (congrArg HahnSeries.order h).trans_lt ?_
  rw [HahnSeries.order_single one_ne_zero]
  exact neg_one_lt_zero

end Line

end ComplementaryLemmas.RegularLisse
