import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.CanonicalSections
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Trace.TwoChart
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists

/-!
# The duality of functions and forms on a two-chart cover of a curve

For a smooth projective connected curve over an algebraically closed field of characteristic zero
covered by two charts, the functions and the sections of the canonical bundle on the charts and
on their overlap are dual by a form that depends only on the product, and the charts of functions
have adapted frames.

## Main statements

* `ClassicalLanglands.DetCohomology.exists_curveDuality`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard
open ClassicalLanglands.DetCohomology.Lattice ClassicalLanglands.DetCohomology.Trace

namespace ClassicalLanglands.DetCohomology

/-- A chart duality transported along isomorphisms of the dual modules. -/
theorem Lattice.ChartDuality.exists_congr {R : Type u} [CommRing R] {M M' L' M₀ M₁ N₀ N₁ K₀ K₁ : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup L'] [Module R L']
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₀]
    [Module R N₀] [AddCommGroup N₁] [Module R N₁] [AddCommGroup K₀] [Module R K₀] [AddCommGroup K₁]
    [Module R K₁] {t : M ≃ₗ[R] M} {ι : M₀ →ₗ[R] M} {ι' : M₁ →ₗ[R] M} {j : N₀ →ₗ[R] M'}
    {j' : N₁ →ₗ[R] M'} (P : ChartDuality t ι ι' j j') (e : M' ≃ₗ[R] L') (e₀ : N₀ ≃ₗ[R] K₀)
    (e₁ : N₁ ≃ₗ[R] K₁) {i : K₀ →ₗ[R] L'} {i' : K₁ →ₗ[R] L'} (h₀ : ∀ n, i (e₀ n) = e (j n))
    (h₁ : ∀ n, i' (e₁ n) = e (j' n)) :
    ∃ Q : ChartDuality t ι ι' i i', ∀ m n, Q.B m (e n) = P.B m n := by
  have hrange : ∀ {N K : Type u} [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K]
      {j : N →ₗ[R] M'} {i : K →ₗ[R] L'} (e₀ : N ≃ₗ[R] K), (∀ n, i (e₀ n) = e (j n)) →
      ∀ n, n ∈ LinearMap.range i ↔ e.symm n ∈ LinearMap.range j := by
    intro N K _ _ _ _ j i e₀ h n
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨e₀.symm l, e.injective (by rw [← h, e₀.apply_symm_apply, e.apply_symm_apply])⟩
    · rintro ⟨l, hl⟩
      exact ⟨e₀ l, by rw [h, hl, e.apply_symm_apply]⟩
  refine ⟨{ B := P.B.compl₂ e.symm.toLinearMap
            bounded := fun n => P.bounded (e.symm n)
            nondegenerate := fun n hn => e.symm.map_eq_zero_iff.1 (P.nondegenerate _ hn)
            exists_rep := fun f hf => ?_
            perp₀ := fun n => (P.perp₀ (e.symm n)).trans (hrange e₀ h₀ n).symm
            perp₁ := fun n => (P.perp₁ (e.symm n)).trans (hrange e₁ h₁ n).symm
            injective₀ := fun a b hab => ?_
            injective₁ := fun a b hab => ?_ },
    fun m n => congrArg (P.B m) (e.symm_apply_apply n)⟩
  · obtain ⟨n, hn⟩ := P.exists_rep f hf
    exact ⟨e n, fun m => (hn m).trans (congrArg (P.B m) (e.symm_apply_apply n)).symm⟩
  · obtain ⟨a, rfl⟩ := e₀.surjective a
    obtain ⟨b, rfl⟩ := e₀.surjective b
    rw [h₀, h₀] at hab
    exact congrArg e₀ (P.injective₀ (e.injective hab))
  · obtain ⟨a, rfl⟩ := e₁.surjective a
    obtain ⟨b, rfl⟩ := e₁.surjective b
    rw [h₁, h₁] at hab
    exact congrArg e₁ (P.injective₁ (e.injective hab))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of k)} [IsSmoothProjectiveCurve f]

/-- **The duality of functions and forms of a curve.** -/
theorem exists_curveDuality (C : TwoChartCover f) :
    letI : ∀ U : X.Opens, Algebra k Γ(X, U) := fun U => (constants f U).toAlgebra
    letI : ∀ U : X.Opens, Module k Γ(Scheme.canonicalBundle f, U) := fun U =>
      Module.compHom _ (constants f U)
    ∃ (v : Γ(X, C.U₀ ⊓ C.U₁)ˣ) (i₀ : Γ(X, C.U₀) →ₐ[k] Γ(X, C.U₀ ⊓ C.U₁))
      (i₁ : Γ(X, C.U₁) →ₐ[k] Γ(X, C.U₀ ⊓ C.U₁))
      (w₀ : Γ(Scheme.canonicalBundle f, C.U₀) →ₗ[k] Γ(Scheme.canonicalBundle f, C.U₀ ⊓ C.U₁))
      (w₁ : Γ(Scheme.canonicalBundle f, C.U₁) →ₗ[k] Γ(Scheme.canonicalBundle f, C.U₀ ⊓ C.U₁))
      (P₀ : ChartDuality (mulUnit k v) i₀.toLinearMap i₁.toLinearMap w₀ w₁),
      (v : Γ(X, C.U₀ ⊓ C.U₁)) = X.presheaf.map (homOfLE inf_le_left).op C.t ∧
      (∀ a, i₀ a = X.presheaf.map (homOfLE inf_le_left).op a) ∧
      (∀ a, i₁ a = X.presheaf.map (homOfLE inf_le_right).op a) ∧
      (∀ a, w₀ a = Scheme.Modules.res _ inf_le_left a) ∧
      (∀ a, w₁ a = Scheme.Modules.res _ inf_le_right a) ∧
      (∀ a w, P₀.B a w = P₀.B 1 (a • w)) ∧
      (∃ (n : ℕ) (F : LaurentFrame (mulUnit k v) n), F.IsAdapted i₀.toLinearMap) ∧
      ∃ (n : ℕ) (F : LaurentFrame (mulUnit k v).symm n), F.IsAdapted i₁.toLinearMap := by
  let _ : ∀ U : X.Opens, Algebra k Γ(X, U) := fun U => (constants f U).toAlgebra
  let _ : ∀ U : X.Opens, Module k Γ(Scheme.canonicalBundle f, U) := fun U =>
    Module.compHom _ (constants f U)
  have _ : ∀ U : X.Opens, IsScalarTower k Γ(X, U) Γ(Scheme.canonicalBundle f, U) := fun U =>
    .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨P, hP, -⟩ := exists_functionDuality C.toTwoChartCurve
  obtain ⟨hF, hF₁⟩ := exists_frames C.toTwoChartCurve
  let L : ∀ U : X.Opens, Ω[Γ(X, U)⁄k] →ₗ[Γ(X, U)] Γ(Scheme.canonicalBundle f, U) := fun U =>
    Scheme.canonicalSections f U
  let sec : ∀ (U : X.Opens), IsAffineOpen U → (Ω[Γ(X, U)⁄k] ≃ₗ[k] Γ(Scheme.canonicalBundle f, U)) :=
    fun U hU => (LinearEquiv.ofBijective (L U)
      (Scheme.canonicalSections_bijective f hU)).restrictScalars k
  have hU₀₁ : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  let lres : ∀ {U V : X.Opens} (h : V ≤ U),
      Γ(Scheme.canonicalBundle f, U) →ₗ[k] Γ(Scheme.canonicalBundle f, V) := fun {U V} h =>
    { toFun := Scheme.Modules.res _ h
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c a => by
        show Scheme.Modules.res _ h (constants f U c • a) = constants f V c • _
        rw [Scheme.Modules.res_smul, map_constants] }
  obtain ⟨Q, hQ⟩ := P.exists_congr (sec _ hU₀₁) (sec _ C.isAffineOpen₀) (sec _ C.isAffineOpen₁)
    (i := lres (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀)) (i' := lres (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁))
    (fun η => (Scheme.canonicalSections_res f (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀) η).symm)
    (fun η => (Scheme.canonicalSections_res f (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁) η).symm)
  refine ⟨coordUnit C.toTwoChartCurve, C.toTwoChartCurve.i₀, C.toTwoChartCurve.i₁, _, _, Q, rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun a w => ?_, hF, hF₁⟩
  obtain ⟨η, rfl⟩ := (sec _ hU₀₁).surjective w
  refine (hQ a η).trans ((hP a η).trans ((hQ 1 (a • η)).symm.trans (congrArg (Q.B 1) ?_)))
  exact (L _).map_smul a η

end ClassicalLanglands.DetCohomology
