import Canon.Lemmas.DerivedGeometry.EtaleLift.StandardPresentation
import Canon.Lemmas.LanglandsStatement.Whittaker.SmoothRetraction
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SmoothPowers
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Extension of a chart

Let `T` and `A` be smooth algebras over a ring, `A` with coordinates, and `C` an algebra that is
smooth over `(S ⧸ I) ⊗ T` and over `(S ⧸ I) ⊗ A`, with the same structure over `S ⧸ I`.  Near
each prime `C` is `E ⧸ I E` with `E` smooth over `S ⊗ T`; the map from `A` lifts to `E`, and the
lifted coordinates have dual derivations over `S`.

## Main results

* `ClassicalLanglands.ChartExtension.exists_smooth_lift`: smooth algebras lift along surjections.
* `ClassicalLanglands.ChartExtension.exists_etale_neighbourhood`: maps extend to étale algebras.
* `ClassicalLanglands.ChartExtension.exists_dual_derivations`: dual derivations lift.
* `ClassicalLanglands.ChartExtension.exists_smooth_extension`: the extension of a chart.
-/

open TensorProduct KaehlerDifferential

universe u

namespace ClassicalLanglands.ChartExtension

/-- An étale algebra lifts along a surjection of rings. -/
theorem exists_etale_extension {R R₀ T₀ : Type u} [CommRing R] [CommRing R₀] [CommRing T₀]
    [Algebra R₀ T₀] [Algebra.Etale R₀ T₀] (π : R →+* R₀) (hπ : Function.Surjective π) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (p : E →+* T₀), Algebra.Etale R E ∧
      Function.Surjective p ∧ RingHom.ker p = (RingHom.ker π).map (algebraMap R E) ∧
      p.comp (algebraMap R E) = (algebraMap R₀ T₀).comp π := by
  obtain ⟨n, F, φ₀, hφ₀, hker, -, hu⟩ :=
    DerivedGeometry.exists_etale_lift (T₀ := T₀) π hπ
  have hF : ∀ q ∈ Ideal.span (Set.range F), φ₀ (MvPolynomial.map π q) = 0 := by
    intro q hq
    have h : MvPolynomial.map π q ∈ RingHom.ker φ₀ := by
      rw [hker]
      have := Ideal.mem_map_of_mem (MvPolynomial.map π) hq
      rwa [Ideal.map_span, ← Set.range_comp] at this
    exact h
  let p : MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range F) →+* T₀ :=
    Ideal.Quotient.lift _ ((φ₀ : _ →+* T₀).comp (MvPolynomial.map π)) hF
  refine ⟨MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range F), inferInstance, inferInstance, p,
    DerivedGeometry.etale_of_square_presentation (Ideal.Quotient.mkₐ_surjective R _)
      (Ideal.Quotient.mkₐ_ker R _) hu, fun t ↦ ?_, le_antisymm (fun x hx ↦ ?_) ?_, ?_⟩
  · obtain ⟨q, rfl⟩ := hφ₀ t
    obtain ⟨q, rfl⟩ := MvPolynomial.map_surjective π hπ q
    exact ⟨Ideal.Quotient.mk _ q, rfl⟩
  · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : MvPolynomial.map π q ∈ (Ideal.span (Set.range F)).map (MvPolynomial.map π) := by
      have h2 : MvPolynomial.map π q ∈ RingHom.ker φ₀ := hx
      rw [hker] at h2
      rwa [Ideal.map_span, ← Set.range_comp]
    obtain ⟨q', hq', h⟩ := (Ideal.mem_map_iff_of_surjective _
      (MvPolynomial.map_surjective π hπ)).1 h1
    have h3 : q - q' ∈ (RingHom.ker π).map (MvPolynomial.C (σ := Fin n)) := by
      rw [← MvPolynomial.ker_map]
      exact RingHom.mem_ker.2 (by rw [map_sub, h, sub_self])
    have h4 : Ideal.Quotient.mk (Ideal.span (Set.range F)) q = Ideal.Quotient.mk _ (q - q') := by
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.2 hq', sub_zero]
    rw [h4]
    have h5 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span (Set.range F))) h3
    rwa [Ideal.map_map] at h5
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    show φ₀ (MvPolynomial.map π (MvPolynomial.C r)) = 0
    rw [MvPolynomial.map_C, RingHom.mem_ker.1 hr, map_zero, map_zero]
  · ext r
    show φ₀ (MvPolynomial.map π (MvPolynomial.C r)) = algebraMap R₀ T₀ (π r)
    rw [MvPolynomial.map_C]
    exact φ₀.commutes _

/-- A smooth algebra lifts along a surjection of rings, near each prime. -/
theorem exists_smooth_lift {R R₀ C : Type u} [CommRing R] [CommRing R₀] [CommRing C]
    [Algebra R₀ C] [Algebra.Smooth R₀ C] (π : R →+* R₀) (hπ : Function.Surjective π)
    (P : Ideal C) [P.IsPrime] :
    ∃ f ∉ P, ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (p : E →+* Localization.Away f),
      Algebra.Smooth R E ∧
      Function.Surjective p ∧ RingHom.ker p = (RingHom.ker π).map (algebraMap R E) ∧
      ∀ r, p (algebraMap R E r) = algebraMap C _ (algebraMap R₀ C (π r)) := by
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R₀) (p := P)
  have : Algebra.Etale (MvPolynomial (Fin n) R₀) (Localization.Away f) := inferInstance
  obtain ⟨E, _, _, p, _, hp, hker, hcomp⟩ := exists_etale_extension (T₀ := Localization.Away f)
    (MvPolynomial.map (σ := Fin n) π) (MvPolynomial.map_surjective π hπ)
  let _ : Algebra R E := ((algebraMap (MvPolynomial (Fin n) R) E).comp MvPolynomial.C).toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin n) R) E := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Smooth R (MvPolynomial (Fin n) R) := ⟨inferInstance, inferInstance⟩
  refine ⟨f, hf, E, inferInstance, inferInstance, p,
    Algebra.Smooth.comp R (MvPolynomial (Fin n) R) E, hp, ?_, fun r ↦ ?_⟩
  · rw [hker, MvPolynomial.ker_map, Ideal.map_map]
    rfl
  · refine (RingHom.congr_fun hcomp (MvPolynomial.C r)).trans ?_
    rw [RingHom.comp_apply, MvPolynomial.map_C, ← IsScalarTower.algebraMap_apply R₀ C]
    exact (IsScalarTower.algebraMap_apply R₀ (MvPolynomial (Fin n) R₀) _ _).symm

/-- A section of an unramified algebra over a closed subscheme is split off by a function. -/
theorem exists_mul_mem_map {R E C : Type u} [CommRing R] [CommRing E] [CommRing C] [Algebra R E]
    [Algebra R C] [Algebra.FormallyUnramified R E] [Algebra.EssFiniteType R E] (σ : E →ₐ[R] C)
    (h : Function.Surjective (algebraMap R C)) :
    ∃ r : E, σ r = 1 ∧
      ∀ x, σ x = 0 → r * x ∈ (RingHom.ker (algebraMap R C)).map (algebraMap R E) := by
  set J := (RingHom.ker (algebraMap R C)).map (algebraMap R E) with hJ
  have hJσ : ∀ x ∈ J, σ x = 0 := fun x hx ↦ by
    have h1 : J ≤ RingHom.ker σ := Ideal.map_le_iff_le_comap.2 fun a ha ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker, σ.commutes]
      exact ha
    exact h1 hx
  let σ' : E ⧸ J →ₐ[R] C := Ideal.Quotient.liftₐ J σ hJσ
  let e : C →ₐ[R] E ⧸ J := (Ideal.Quotient.liftₐ (RingHom.ker (Algebra.ofId R C))
    (Algebra.ofId R (E ⧸ J)) fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_map_of_mem _ ha)).comp
        (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R C) h).symm.toAlgHom
  have he : (σ'.comp e).comp σ = σ := AlgHom.ext fun x ↦ by
    obtain ⟨a, ha⟩ := h (σ x)
    rw [AlgHom.comp_apply, ← ha, AlgHom.commutes]
  let q : E →ₐ[R] E ⧸ J := Ideal.Quotient.mkₐ R J
  let w := Algebra.TensorProduct.productMap (e.comp σ) q
  obtain ⟨r, hr⟩ := Ideal.Quotient.mkₐ_surjective R J (w (Algebra.FormallyUnramified.elem R E))
  refine ⟨r, ?_, fun x hx ↦ ?_⟩
  · have h1 : σ'.comp w = σ.comp (Algebra.TensorProduct.lmul' R) :=
      Algebra.TensorProduct.ext' fun a b ↦ by
        rw [AlgHom.comp_apply, Algebra.TensorProduct.productMap_apply_tmul, map_mul]
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
        exact congrArg (· * σ b) (AlgHom.congr_fun he a)
    have h2 := AlgHom.congr_fun h1 (Algebra.FormallyUnramified.elem R E)
    rw [AlgHom.comp_apply, ← hr, AlgHom.comp_apply, Algebra.FormallyUnramified.lmul_elem,
      map_one] at h2
    exact h2
  · refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    have h1 : Ideal.Quotient.mk J x = w (1 ⊗ₜ x) := by
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
      rfl
    have h2 : w (x ⊗ₜ 1) = 0 := by
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, AlgHom.comp_apply, hx,
        map_zero]
    rw [mul_comm, map_mul, h1]
    refine (congrArg (w (1 ⊗ₜ x) * ·) hr).trans ?_
    show w (1 ⊗ₜ x) * w (Algebra.FormallyUnramified.elem R E) = 0
    rw [← map_mul, Algebra.FormallyUnramified.one_tmul_mul_elem, map_mul, h2, zero_mul]

/-- Inverting a function that is one on a closed subscheme. -/
theorem exists_etale_restrict {E C : Type u} [CommRing E] [CommRing C] (p : E →+* C) {I : Ideal E}
    (hI : I ≤ RingHom.ker p) {r : E} (hr : p r = 1) (h : ∀ x, p x = 0 → r * x ∈ I) :
    ∃ (E' : Type u) (_ : CommRing E') (ι : E →+* E') (p' : E' →+* C), ι.Etale ∧ IsUnit (ι r) ∧
      p'.comp ι = p ∧ RingHom.ker p' = I.map ι := by
  have hu : IsUnit (p r) := hr ▸ isUnit_one
  have hl : (IsLocalization.Away.lift (S := Localization.Away r) r hu).comp (algebraMap E _) = p :=
    IsLocalization.Away.lift_comp r hu
  have h3 : IsUnit (algebraMap E (Localization.Away r) r) :=
    IsLocalization.Away.algebraMap_isUnit r
  refine ⟨Localization.Away r, inferInstance, algebraMap E _, IsLocalization.Away.lift r hu,
    (RingHom.etale_algebraMap (R := E) (S := Localization.Away r)).2
      (Algebra.Etale.of_isLocalizationAway r), h3, hl, le_antisymm (fun x hx ↦ ?_) ?_⟩
  · obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj r x
    have h1 : p y = 0 := by
      rw [← hl, RingHom.comp_apply, ← hy, map_mul, RingHom.mem_ker.1 hx, zero_mul]
    have h2 := Ideal.mem_map_of_mem (algebraMap E (Localization.Away r)) (h y h1)
    rw [map_mul, ← hy] at h2
    exact (Ideal.mul_unit_mem_iff_mem _ (h3.pow n)).1 ((Ideal.unit_mul_mem_iff_mem _ h3).1 h2)
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, hl]
    exact hI hx

/-- A map of an algebra with étale coordinates to a closed subscheme extends to an étale
neighbourhood of it. -/
theorem exists_etale_neighbourhood {k A E C : Type u} [CommRing k] [CommRing A] [CommRing E]
    [CommRing C] [Algebra k A] [Algebra k E] [Algebra k C] {n : ℕ} {a : Fin n → A}
    (ha : (MvPolynomial.aeval a : MvPolynomial (Fin n) k →ₐ[k] A).toRingHom.Etale)
    (p : E →ₐ[k] C) (hp : Function.Surjective p) (ψ : A →ₐ[k] C) :
    ∃ (E' : Type u) (_ : CommRing E') (ι : E →+* E') (p' : E' →+* C) (Ψ : A →+* E'),
      ι.Smooth ∧ p'.comp ι = p ∧ p'.comp Ψ = ψ ∧
        Ψ.comp (algebraMap k A) = ι.comp (algebraMap k E) ∧
        RingHom.ker p' = (RingHom.ker p).map ι := by
  choose b hb using fun i ↦ hp (ψ (a i))
  let _ : Algebra (MvPolynomial (Fin n) k) A := (MvPolynomial.aeval a).toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) k) E := (MvPolynomial.aeval b).toRingHom.toAlgebra
  let _ : Algebra E C := p.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) k) C :=
    (p.toRingHom.comp (MvPolynomial.aeval b).toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) k) E C := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale (MvPolynomial (Fin n) k) A := ha
  have hpoly : ψ.comp (MvPolynomial.aeval a) = p.comp (MvPolynomial.aeval b) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [hb]
  let ψ' : A →ₐ[MvPolynomial (Fin n) k] C :=
    { ψ with commutes' := fun q ↦ AlgHom.congr_fun hpoly q }
  let σ : E ⊗[MvPolynomial (Fin n) k] A →ₐ[E] C :=
    Algebra.TensorProduct.lift (Algebra.ofId E C) ψ' fun _ _ ↦ Commute.all _ _
  obtain ⟨r, hr, h⟩ := exists_mul_mem_map σ hp
  have hI : (RingHom.ker (algebraMap E C)).map (algebraMap E (E ⊗[MvPolynomial (Fin n) k] A)) ≤
      RingHom.ker (σ : E ⊗[MvPolynomial (Fin n) k] A →+* C) :=
    Ideal.map_le_iff_le_comap.2 fun x hx ↦ (σ.commutes x).trans hx
  obtain ⟨E', _, ι, p', hι, -, hp', hker⟩ :=
    exists_etale_restrict (σ : E ⊗[MvPolynomial (Fin n) k] A →+* C) hI hr h
  have hs : (algebraMap E (E ⊗[MvPolynomial (Fin n) k] A)).Smooth :=
    RingHom.smooth_algebraMap.2 inferInstance
  refine ⟨E', inferInstance, ι.comp (algebraMap E _), p',
    ι.comp (Algebra.TensorProduct.includeRight : A →ₐ[MvPolynomial (Fin n) k] _).toRingHom,
    hs.comp ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hι).2, ?_, ?_, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, hp']
    exact RingHom.ext fun x ↦ σ.commutes x
  · rw [← RingHom.comp_assoc, hp']
    refine RingHom.ext fun x ↦ ?_
    have h1 : σ (1 ⊗ₜ x) = Algebra.ofId E C 1 * ψ' x :=
      Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _
    exact h1.trans (by rw [map_one, one_mul]; rfl)
  · refine RingHom.ext fun c ↦ congrArg ι ?_
    have h1 : algebraMap k A c = algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.C c) :=
      (MvPolynomial.aeval_C a c).symm
    have h2 : algebraMap k E c = algebraMap (MvPolynomial (Fin n) k) E (MvPolynomial.C c) :=
      (MvPolynomial.aeval_C b c).symm
    show 1 ⊗ₜ algebraMap k A c = algebraMap k E c ⊗ₜ 1
    rw [h1, h2, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  · rw [hker, Ideal.map_map]
    rfl

/-- Functions on a smooth algebra with unique dual derivations are étale coordinates. -/
theorem etale_aeval {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    {n : ℕ} {a : Fin n → A}
    (ha : ∀ d : Fin n → A, ∃! D : Derivation k A A, ∀ i, D (a i) = d i) :
    (MvPolynomial.aeval a : MvPolynomial (Fin n) k →ₐ[k] A).toRingHom.Etale := by
  classical
  let _ : Algebra (MvPolynomial (Fin n) k) A := (MvPolynomial.aeval a).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (MvPolynomial.aeval_C a c).symm
  choose D hD _ using fun j ↦ ha (Pi.single j 1)
  -- the differentials of the functions are a basis
  have hli : LinearIndependent A fun i ↦ KaehlerDifferential.D k A (a i) := by
    refine Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_
    have h1 := congrArg (D j).liftKaehlerDifferential hg
    simpa [hD, Pi.single_apply] using h1
  have hsp : ⊤ ≤ Submodule.span A (Set.range fun i ↦ KaehlerDifferential.D k A (a i)) := by
    intro ω _
    have h1 : ω = ∑ i, (D i).liftKaehlerDifferential ω • KaehlerDifferential.D k A (a i) := by
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff A _).1 fun l ↦ ?_)
      have h2 : l.compDer (KaehlerDifferential.D k A) =
          ∑ i, l (KaehlerDifferential.D k A (a i)) • D i := by
        obtain ⟨E, -, hE⟩ := ha fun i ↦ l (KaehlerDifferential.D k A (a i))
        refine (hE _ fun i ↦ rfl).trans (hE _ fun j ↦ ?_).symm
        change Derivation.coeFnAddMonoidHom (∑ i, l (KaehlerDifferential.D k A (a i)) • D i)
          (a j) = _
        simp [Derivation.coeFnAddMonoidHom, hD, Pi.single_apply]
      have h3 : l = ∑ i, l (KaehlerDifferential.D k A (a i)) • (D i).liftKaehlerDifferential := by
        refine (linearMapEquivDerivation k A).injective (h2.trans ?_)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
        exact congrArg _ ((linearMapEquivDerivation k A).apply_symm_apply (D i)).symm
      rw [map_sub, map_sum, sub_eq_zero]
      refine (LinearMap.congr_fun h3 ω).trans ?_
      simp [mul_comm]
    rw [h1]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b := Module.Basis.mk hli hsp
  have hb : mapBaseChange k (MvPolynomial (Fin n) k) A =
      (((mvPolynomialBasis k (Fin n)).baseChange A).equiv b (Equiv.refl _)).toLinearMap := by
    refine ((mvPolynomialBasis k (Fin n)).baseChange A).ext fun i ↦ ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.mk_apply]
    simp [mapBaseChange_tmul, RingHom.algebraMap_toAlgebra]
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) A :=
    Algebra.FormallyEtale.of_bijective_mapBaseChange k _ _ (hb ▸ LinearEquiv.bijective _)
  have : Algebra.FinitePresentation (MvPolynomial (Fin n) k) A :=
    .of_restrict_scalars_finitePresentation k _ _
  exact (RingHom.etale_algebraMap (R := MvPolynomial (Fin n) k) (S := A)).2 ⟨inferInstance,
    inferInstance⟩

/-- Derivations of a closed subscheme of a smooth scheme lift to it. -/
theorem exists_derivation_lift {S E C : Type u} [CommRing S] [CommRing E] [CommRing C]
    [Algebra S E] [Algebra.Smooth S E] [Algebra S C] (p : E →ₐ[S] C) (hp : Function.Surjective p)
    (d : Derivation S C C) : ∃ D : Derivation S E E, ∀ x, p (D x) = d (p x) := by
  let _ : Algebra E C := p.toRingHom.toAlgebra
  have : IsScalarTower S E C := IsScalarTower.of_algebraMap_eq fun s ↦ (p.commutes s).symm
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (Algebra.linearMap E C)
    (d.compAlgebraMap E).liftKaehlerDifferential hp
  refine ⟨h.compDer (KaehlerDifferential.D S E), fun x ↦ ?_⟩
  refine (LinearMap.congr_fun hh (KaehlerDifferential.D S E x)).trans ?_
  rw [Derivation.liftKaehlerDifferential_comp_D]
  rfl

/-- Derivations dual to functions on a closed subscheme of a smooth scheme extend to derivations
dual to given extensions of the functions, near the subscheme. -/
theorem exists_dual_derivations {S E C : Type u} [CommRing S] [CommRing E] [CommRing C]
    [Algebra S E] [Algebra.Smooth S E] [Algebra S C] (p : E →ₐ[S] C) (hp : Function.Surjective p)
    {n : ℕ} (x : Fin n → E) (d : Fin n → Derivation S C C)
    (hd : ∀ i j, d i (p (x j)) = if i = j then 1 else 0) :
    ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra S E') (ι : E →ₐ[S] E') (p' : E' →ₐ[S] C),
      ι.toRingHom.Smooth ∧ p'.comp ι = p ∧ RingHom.ker p' = (RingHom.ker p).map ι ∧
        ∃ D : Fin n → Derivation S E' E', ∀ i j, D i (ι (x j)) = if i = j then 1 else 0 := by
  choose D hD using fun i ↦ exists_derivation_lift p hp (d i)
  let M : Matrix (Fin n) (Fin n) E := Matrix.of fun i j ↦ D i (x j)
  have hM : p M.det = 1 := by
    rw [AlgHom.map_det, ← Matrix.det_one (n := Fin n) (R := C)]
    congr 1
    ext i j
    simp [M, hD, hd, Matrix.one_apply]
  obtain ⟨E', _, ι, p', hι, hu, hp', hker⟩ := exists_etale_restrict (p : E →+* C)
    (I := RingHom.ker p) le_rfl hM fun y hy ↦ Ideal.mul_mem_left _ _ hy
  let _ : Algebra S E' := (ι.comp (algebraMap S E)).toAlgebra
  let _ : Algebra E E' := ι.toAlgebra
  have : IsScalarTower S E E' := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale E E' := hι
  choose D' hD' using fun i ↦ SatakeTheory.exists_derivation_algebraMap (B := E') (D i)
  let M' : Matrix (Fin n) (Fin n) E' := M.map ι
  have hM' : IsUnit M'.det := RingHom.map_det ι M ▸ hu
  refine ⟨E', inferInstance, inferInstance, { ι with commutes' := fun _ ↦ rfl },
    { p' with commutes' := fun s ↦ (RingHom.congr_fun hp' _).trans (p.commutes s) },
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hι).2,
    AlgHom.ext fun y ↦ RingHom.congr_fun hp' y, hker, fun i ↦ ∑ l, M'⁻¹ i l • D' l,
    fun i j ↦ ?_⟩
  have h1 : (M'⁻¹ * M') i j = if i = j then 1 else 0 := by
    rw [Matrix.nonsing_inv_mul _ hM', Matrix.one_apply]
  rw [← h1, Matrix.mul_apply]
  change Derivation.coeFnAddMonoidHom (∑ l, M'⁻¹ i l • D' l) (ι (x j)) = _
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg (M'⁻¹ i l * ·) (hD' l (x j))

/-- A derivation of an algebra extends to a smooth algebra over a product with it, killing the
functions on the other factor. -/
theorem exists_derivation_of_smooth {k K A C : Type u} [CommRing k] [CommRing K] [CommRing A]
    [CommRing C] [Algebra k K] [Algebra k A] [Algebra k C] {ψ : K ⊗[k] A →ₐ[k] C}
    (hψ : ψ.toRingHom.Smooth) (D : Derivation k A A) :
    ∃ d : Derivation k C C, (∀ s, d (ψ (s ⊗ₜ 1)) = 0) ∧
      ∀ x, d (ψ (1 ⊗ₜ x)) = ψ (1 ⊗ₜ D x) := by
  let D₁ : Derivation k (K ⊗[k] A) (K ⊗[k] A) :=
    Derivation.mk' ((D : A →ₗ[k] A).lTensor K) fun x y ↦ by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, smul_add, add_smul]; abel
      | tmul s a =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, smul_add, add_smul]; abel
        | tmul t b => simp [TensorProduct.tmul_add, mul_comm]
  let _ : Algebra (K ⊗[k] A) C := ψ.toRingHom.toAlgebra
  have : IsScalarTower k (K ⊗[k] A) C := IsScalarTower.of_algebraMap_eq' ψ.comp_algebraMap.symm
  have : Algebra.Smooth (K ⊗[k] A) C := hψ
  obtain ⟨d, hd⟩ := SatakeTheory.exists_derivation_algebraMap (B := C) D₁
  refine ⟨d, fun s ↦ (hd (s ⊗ₜ 1)).trans ?_, fun x ↦ hd (1 ⊗ₜ x)⟩
  show ψ (s ⊗ₜ D 1) = 0
  rw [Derivation.map_one_eq_zero, TensorProduct.tmul_zero, map_zero]

variable {k S T C A : Type u} [CommRing k] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
  [CommRing C] [Algebra k C] [CommRing A] [Algebra k A]

/-- **Extension of a chart.**  A smooth algebra over a closed subscheme extends near each prime,
with a map from an algebra with coordinates and derivations dual to these. -/
theorem exists_smooth_extension [Algebra.Smooth k T] [Algebra.Smooth k A]
    {I : Ideal S} {n : ℕ} (a : Fin n → A)
    (ha : ∀ d : Fin n → A, ∃! D : Derivation k A A, ∀ i, D (a i) = d i)
    (φ : (S ⧸ I) ⊗[k] T →ₐ[k] C) (ψ : (S ⧸ I) ⊗[k] A →ₐ[k] C)
    (h : φ.comp Algebra.TensorProduct.includeLeft = ψ.comp Algebra.TensorProduct.includeLeft)
    (hφ : φ.toRingHom.Smooth) (hψ : ψ.toRingHom.Smooth) (P : PrimeSpectrum C) :
    ∃ f : C, f ∉ P.asIdeal ∧ ∃ (E : Type u) (_ : CommRing E) (_ : Algebra k E)
      (Φ : S ⊗[k] T →ₐ[k] E) (Ψ : A →ₐ[k] E) (π : E →ₐ[k] Localization.Away f),
      Φ.toRingHom.Smooth ∧ Function.Surjective π ∧
      RingHom.ker π = I.map (Φ.comp Algebra.TensorProduct.includeLeft).toRingHom ∧
      (∀ s t, π (Φ (s ⊗ₜ t)) = algebraMap C _ (φ (Ideal.Quotient.mk I s ⊗ₜ t))) ∧
      (∀ x, π (Ψ x) = algebraMap C _ (ψ (1 ⊗ₜ x))) ∧
      ∃ D : Fin n → Derivation k E E, (∀ i s, D i (Φ (s ⊗ₜ 1)) = 0) ∧
        ∀ i j, D i (Ψ (a j)) = if i = j then 1 else 0 := by
  classical
  -- a smooth extension over the product with `T`
  let π₀ : S ⊗[k] T →ₐ[k] (S ⧸ I) ⊗[k] T :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (AlgHom.id k T)
  have hπ₀ : Function.Surjective π₀ :=
    TensorProduct.map_surjective (Ideal.Quotient.mkₐ_surjective k I) Function.surjective_id
  have hker : RingHom.ker π₀ =
      I.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] T).toRingHom := by
    have h1 := Algebra.TensorProduct.rTensor_ker (R := k) (S := k) (C := T) (Ideal.Quotient.mkₐ k I)
      (Ideal.Quotient.mkₐ_surjective k I)
    have h2 : RingHom.ker (Ideal.Quotient.mkₐ k I) = I := Ideal.mk_ker
    rw [h2] at h1
    exact h1
  let _ : Algebra ((S ⧸ I) ⊗[k] T) C := φ.toRingHom.toAlgebra
  have : Algebra.Smooth ((S ⧸ I) ⊗[k] T) C := hφ
  obtain ⟨f, hf, E₀, _, _, p₀, _, hp₀, hker₀, hπp₀⟩ :=
    exists_smooth_lift (C := C) (π₀ : S ⊗[k] T →+* (S ⧸ I) ⊗[k] T) hπ₀ P.asIdeal
  let _ : Algebra k E₀ := ((algebraMap (S ⊗[k] T) E₀).comp (algebraMap k _)).toAlgebra
  let p₀' : E₀ →ₐ[k] Localization.Away f :=
    { p₀ with commutes' := fun c ↦ (hπp₀ _).trans (by
        refine (congrArg (algebraMap C _) (φ.commutes c)).trans ?_
        exact (IsScalarTower.algebraMap_apply k C _ c).symm) }
  -- an étale neighbourhood to which the coordinates extend
  let j : C →ₐ[k] Localization.Away f := IsScalarTower.toAlgHom k C _
  let ψ' : (S ⧸ I) ⊗[k] A →ₐ[k] Localization.Away f := j.comp ψ
  have hj : j.toRingHom.Smooth :=
    (RingHom.smooth_algebraMap (R := C) (S := Localization.Away f)).2 inferInstance
  have hψ' : ψ'.toRingHom.Smooth := hψ.comp hj
  obtain ⟨E₁, _, ι₁, p₁, Ψ₁, hι₁, hp₁, hΨ₁, hk₁, hker₁⟩ :=
    exists_etale_neighbourhood (etale_aeval ha) p₀' hp₀
      (ψ'.comp Algebra.TensorProduct.includeRight)
  let σ₁ : S →+* E₁ := ι₁.comp ((algebraMap (S ⊗[k] T) E₀).comp (algebraMap S (S ⊗[k] T)))
  let _ : Algebra S E₁ := σ₁.toAlgebra
  let _ : Algebra S (Localization.Away f) := (p₁.comp σ₁).toAlgebra
  have : Algebra.Smooth S E₁ := by
    have h1 : (algebraMap S (S ⊗[k] T)).Smooth := RingHom.smooth_algebraMap.2 inferInstance
    have h2 : (algebraMap (S ⊗[k] T) E₀).Smooth := RingHom.smooth_algebraMap.2 inferInstance
    exact (h1.comp h2).comp hι₁
  let p₁' : E₁ →ₐ[S] Localization.Away f := { p₁ with commutes' := fun _ ↦ rfl }
  have hp₁' : Function.Surjective p₁' := fun y ↦ by
    obtain ⟨x, rfl⟩ := hp₀ y
    exact ⟨ι₁ x, RingHom.congr_fun hp₁ x⟩
  have hS : ∀ s, algebraMap S (Localization.Away f) s = ψ' (Ideal.Quotient.mk I s ⊗ₜ 1) :=
    fun s ↦ (RingHom.congr_fun hp₁ _).trans ((hπp₀ _).trans
      (congrArg (algebraMap C _) (AlgHom.congr_fun h (Ideal.Quotient.mk I s))))
  choose D hD _ using fun i ↦ ha (Pi.single i 1)
  choose d hd₀ hd using fun i ↦ exists_derivation_of_smooth hψ' (D i)
  let d' (i : Fin n) : Derivation S (Localization.Away f) (Localization.Away f) :=
    Derivation.mk' { toFun := d i
                     map_add' := map_add (d i)
                     map_smul' := fun s y ↦ by
                       rw [Algebra.smul_def, Derivation.leibniz, hS, hd₀, smul_zero, add_zero,
                         ← hS, smul_eq_mul, RingHom.id_apply, Algebra.smul_def] } (d i).leibniz
  have hd' : ∀ i l, d' i (p₁' (Ψ₁ (a l))) = if i = l then 1 else 0 := fun i l ↦ by
    refine (congrArg (d i) (RingHom.congr_fun hΨ₁ (a l))).trans ((hd i (a l)).trans ?_)
    rw [hD, Pi.single_apply]
    split_ifs with h1 h2 h2
    · exact map_one ψ'
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [TensorProduct.tmul_zero, map_zero]
  obtain ⟨E, _, _, ι₂, p₂, hι₂, hp₂, hker₂, D', hD'⟩ :=
    exists_dual_derivations p₁' hp₁' (fun l ↦ Ψ₁ (a l)) d' hd'
  let _ : Algebra k E := ((algebraMap S E).comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S E := IsScalarTower.of_algebraMap_eq' rfl
  have hk : ∀ c : k, algebraMap k E c =
      ι₂ (ι₁ (algebraMap (S ⊗[k] T) E₀ (algebraMap k (S ⊗[k] T) c))) := fun c ↦
    (ι₂.commutes (algebraMap k S c)).symm
  let Φ : S ⊗[k] T →ₐ[k] E :=
    { (ι₂ : E₁ →+* E).comp (ι₁.comp (algebraMap (S ⊗[k] T) E₀)) with
      commutes' := fun c ↦ (hk c).symm }
  let Ψ : A →ₐ[k] E :=
    { (ι₂ : E₁ →+* E).comp Ψ₁ with
      commutes' := fun c ↦ (congrArg ι₂ (RingHom.congr_fun hk₁ c)).trans (hk c).symm }
  let π : E →ₐ[k] Localization.Away f :=
    { p₂ with commutes' := fun c ↦ (p₂.commutes (algebraMap k S c)).trans ((hS _).trans
        (ψ'.commutes c)) }
  have hp₂' : ∀ x, p₂ (ι₂ x) = p₁ x := fun x ↦ AlgHom.congr_fun hp₂ x
  refine ⟨f, hf, E, inferInstance, inferInstance, Φ, Ψ, π, ?_, fun y ↦ ?_, ?_, fun s t ↦ ?_,
    fun x ↦ ?_, fun i ↦ (D' i).restrictScalars k, fun i s ↦ ?_, hD'⟩
  · have h2 : (algebraMap (S ⊗[k] T) E₀).Smooth := RingHom.smooth_algebraMap.2 inferInstance
    exact (h2.comp hι₁).comp hι₂
  · obtain ⟨x, rfl⟩ := hp₁' y
    exact ⟨ι₂ x, hp₂' x⟩
  · refine hker₂.trans ?_
    have h1 : RingHom.ker p₁' = (RingHom.ker p₀).map ι₁ := hker₁
    have h2 : RingHom.ker p₀ = (RingHom.ker π₀).map (algebraMap (S ⊗[k] T) E₀) := hker₀
    rw [h1, h2, hker, Ideal.map_map, Ideal.map_map]
    exact Ideal.map_map _ _
  · exact (hp₂' _).trans ((RingHom.congr_fun hp₁ _).trans (hπp₀ _))
  · exact (hp₂' _).trans (RingHom.congr_fun hΨ₁ x)
  · have h1 : Φ (s ⊗ₜ 1) = algebraMap S E s := ι₂.commutes s
    rw [h1]
    exact (D' i).map_algebraMap s

end ClassicalLanglands.ChartExtension
