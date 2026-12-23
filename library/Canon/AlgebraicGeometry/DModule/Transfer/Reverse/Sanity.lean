import Canon.AlgebraicGeometry.DModule.Transfer.Reverse
import Canon.Lemmas.ComplementaryLemmas.DensityOperators.Delta

noncomputable section

namespace ComplementaryLemmas.TransferBimoduleRev

universe u v

open scoped Manifold ContDiff
open TopologicalSpace Set DerivedGeometry DensityOperators

/-- The order of operators between algebras along `φ` is Grothendieck's, for the module
structure that `φ` gives. -/
theorem mem_diffOpOrderLT_iff {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (φ : B →ₐ[k] A) (n : ℕ) (P : B →ₗ[k] A) :
    letI := Module.compHom A φ.toRingHom
    haveI : IsScalarTower k B A :=
      ⟨fun c b y => (congrArg (· • y) (map_smul φ c b)).trans (smul_assoc c (φ b) y)⟩
    P ∈ Algebra.diffOpOrderLT φ (n + 1) ↔ IsDifferentialOperatorLE B n P := by
  induction n generalizing P with
  | zero =>
    refine forall_congr' fun b => ?_
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot, LinearMap.ext_iff]
    exact forall_congr' fun x => sub_eq_zero
  | succ n ih => exact forall_congr' fun b => ih _

/-- The differential operators between algebras along `φ` are those of
`Algebra.diffOpAlong`. -/
theorem mem_diffOpAlong_iff {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (φ : B →ₐ[k] A) (P : B →ₗ[k] A) :
    P ∈ Algebra.diffOpAlong φ ↔ P ∈ operatorsAlong φ B A := by
  have hmono : Monotone (Algebra.diffOpOrderLT φ) := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero =>
      rw [Algebra.diffOpOrderLT_zero]
      exact bot_le
    | succ n ih => exact fun P hP b => ih (hP b)
  refine (Submodule.mem_iSup_of_directed _ hmono.directed_le).trans ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (mem_diffOpOrderLT_iff φ n P).1 (hmono n.le_succ hn)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, (mem_diffOpOrderLT_iff φ n P).2 hn⟩

/-- Composites with linear maps are differential operators. -/
theorem conj_mem {k A B X Y X' Y' : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (φ : B →ₐ[k] A) [AddCommGroup X] [Module k X] [Module B X] [IsScalarTower k B X]
    [AddCommGroup Y] [Module k Y] [Module A Y] [IsScalarTower k A Y] [AddCommGroup X'] [Module k X']
    [Module B X'] [IsScalarTower k B X'] [AddCommGroup Y'] [Module k Y'] [Module A Y']
    [IsScalarTower k A Y'] (a : Y →ₗ[A] Y') (b : X' →ₗ[B] X) {P : X →ₗ[k] Y}
    (hP : P ∈ operatorsAlong φ X Y) :
    a.restrictScalars k ∘ₗ P ∘ₗ b.restrictScalars k ∈ operatorsAlong φ X' Y' := by
  obtain ⟨n, hP⟩ := hP
  let := Module.compHom Y φ.toRingHom
  have : IsScalarTower k B Y :=
    ⟨fun c b y => (congrArg (· • y) (map_smul φ c b)).trans (smul_assoc c (φ b) y)⟩
  let := Module.compHom Y' φ.toRingHom
  have : IsScalarTower k B Y' :=
    ⟨fun c b y => (congrArg (· • y) (map_smul φ c b)).trans (smul_assoc c (φ b) y)⟩
  have ha : IsDifferentialOperatorLE B 0 (a.restrictScalars k) := fun c y => map_smul a (φ c) y
  have hb : IsDifferentialOperatorLE B 0 (b.restrictScalars k) := fun c x => map_smul b c x
  exact ⟨0 + (n + 0), ha.comp (IsDifferentialOperatorLE.comp hP hb)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type v} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ω N]

section Point

variable {U : Opens M} {V : Opens ℝ} (h0 : (0 : ℝ) ∈ V)
  (h : MapsTo (fun _ : M => (0 : ℝ)) U V)

/-- **A point in a line**: the derivatives of the delta function are sections of `𝒟_{ℝ ← M}`, where
`M` is mapped to the origin of the line. -/
theorem delta_mem (j : ℕ) (x : densitySections I M U) :
    (delta h0 ∘ₗ lineTranspose V ^ j).smulRight x ∈
      transferBimoduleRev (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ω fun _ : M => (0 : ℝ)) U V
        h := by
  let φ := realAnalyticPullback
    (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ω fun _ : M => (0 : ℝ)) h
  let := Module.compHom (densitySections I M U) φ.toRingHom
  have : IsScalarTower ℂ (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) (densitySections I M U) :=
    ⟨fun c a s => smul_assoc c (φ a) s⟩
  exact ⟨j, isDifferentialOperatorLE_delta h0 (fun _ _ => rfl) j x⟩

/-- **A point in a line**: there are no other sections than the combinations of the derivatives of
the delta function. -/
theorem exists_eq_sum_delta {P : densitySections 𝓘(ℝ, ℝ) ℝ V →ₗ[ℂ] densitySections I M U}
    (hP : P ∈ transferBimoduleRev
      (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ω fun _ : M => (0 : ℝ)) U V h) :
    ∃ (n : ℕ) (x : ℕ → densitySections I M U), ∀ s, P s =
      ∑ j ∈ Finset.range (n + 1), delta h0 ((lineTranspose V)^[j] s) • x j := by
  let φ := realAnalyticPullback
    (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ω fun _ : M => (0 : ℝ)) h
  let := Module.compHom (densitySections I M U) φ.toRingHom
  have : IsScalarTower ℂ (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) (densitySections I M U) :=
    ⟨fun c a s => smul_assoc c (φ a) s⟩
  obtain ⟨n, hP⟩ := hP
  exact ⟨n, DensityOperators.exists_eq_sum_delta h0 (fun _ _ => rfl) hP⟩

include h0 in
/-- **Locality**: the value at another point of the line is no section of `𝒟_{ℝ ← M}`. -/
theorem eval_not_mem {c : ℝ} (hc : c ∈ V) (hc0 : c ≠ 0) {x : densitySections I M U} (hx : x ≠ 0) :
    ¬∃ P ∈ transferBimoduleRev
      (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ω fun _ : M => (0 : ℝ)) U V h,
      ∀ s, P s = s.1 ⟨c, hc⟩ • x := by
  rintro ⟨P, hP, hs⟩
  obtain ⟨n, y, hy⟩ := exists_eq_sum_delta h0 h hP
  let e := chartCoeff 𝓘(ℝ, ℝ) (0 : ℝ) (subset_source V)
  have h1 := hy (e.symm (lineCoord V ^ (n + 1)))
  rw [Finset.sum_eq_zero fun j hj => ?_, hs] at h1
  · have h2 : (e.symm (lineCoord V ^ (n + 1))).1 ⟨c, hc⟩ ≠ 0 := by
      change (c : ℂ) ^ (n + 1) * ((jacobian 𝓘(ℝ, ℝ) c 0 c : ℝ) : ℂ) ≠ 0
      exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hc0)) (Complex.ofReal_ne_zero.2
        (jacobian_ne_zero 𝓘(ℝ, ℝ) (mem_chart_source ℝ c) (subset_source V hc)))
    exact (smul_ne_zero h2 hx) h1
  · have h3 := PointSupport.eval_iterate_pow (ε := evalZero h0) lineDeriv_lineCoord
      Complex.ofReal_zero j (n + 1)
    rw [if_neg (by have := Finset.mem_range.1 hj; omega)] at h3
    rw [delta_iterate, LinearEquiv.apply_symm_apply, h3, mul_zero, zero_smul]

end Point

/-- **The Lie derivative**: minus the derivative of the coefficient of a density in a chart is a
section of `𝒟_{N ← N}`. -/
theorem exists_lieDerivative [J.Boundaryless] (p : N) {V : Opens N}
    (hV : (V : Set N) ⊆ (chartAt H' p).source) (v : E') :
    ∃ P ∈ transferBimoduleRev (contMDiff_id : ContMDiff J J ω (id : N → N)) V V (mapsTo_id _),
      ∀ s (y : V), (P s).1 y * (jacobian J p y.1 y.1 : ℂ) =
        -fderiv ℝ (chartRep J p fun z : V => s.1 z * (jacobian J p z.1 z.1 : ℂ))
          (extChartAt J p y.1) v := by
  let e := chartCoeff J p hV
  let D := partialDeriv J p hV v
  have he : IsDifferentialOperatorLE (realAnalyticSubalgebra J N V) 0
      (e.toLinearMap.restrictScalars ℂ) := fun a b => map_smul e a b
  have he' : IsDifferentialOperatorLE (realAnalyticSubalgebra J N V) 0
      (e.symm.toLinearMap.restrictScalars ℂ) := fun a b => map_smul e.symm a b
  have hD := DerivedGeometry.Derivation.isDifferentialOperatorLE_one D
  refine ⟨_, ⟨_, (he'.comp (hD.comp he)).smul (-1 : ℂ)⟩, fun s y => ?_⟩
  have h := congrArg (fun a => a.1 y) (e.apply_symm_apply (D (e s)))
  change (-1 : ℂ) * (e.symm (D (e s))).1 y * (jacobian J p y.1 y.1 : ℂ) = -(D (e s)).1 y
  rw [← h, mul_assoc, neg_one_mul]
  rfl

/-- **Twisting by densities**: if the densities on `U` and on `V` are free with one generator, then
`𝒟_{N ← M}` becomes `𝒟_{M → N}`. -/
theorem mem_iff_conj_mem {f : M → N} (hf : ContMDiff I J ω f) {U : Opens M} {V : Opens N}
    (h : MapsTo f U V)
    (e : densitySections I M U ≃ₗ[realAnalyticSubalgebra I M U] realAnalyticSubalgebra I M U)
    (e' : densitySections J N V ≃ₗ[realAnalyticSubalgebra J N V] realAnalyticSubalgebra J N V)
    (P : densitySections J N V →ₗ[ℂ] densitySections I M U) :
    P ∈ transferBimoduleRev hf U V h ↔
      e.toLinearMap.restrictScalars ℂ ∘ₗ P ∘ₗ e'.symm.toLinearMap.restrictScalars ℂ ∈
        transferBimodule hf U V h := by
  rw [mem_diffOpAlong_iff]
  refine ⟨fun hP => conj_mem _ e.toLinearMap e'.symm.toLinearMap hP, fun hP => ?_⟩
  have h1 := conj_mem _ e.symm.toLinearMap e'.toLinearMap hP
  have h2 : e.symm.toLinearMap.restrictScalars ℂ ∘ₗ (e.toLinearMap.restrictScalars ℂ ∘ₗ P ∘ₗ
      e'.symm.toLinearMap.restrictScalars ℂ) ∘ₗ e'.toLinearMap.restrictScalars ℂ = P :=
    LinearMap.ext fun s => (e.symm_apply_apply _).trans (congrArg P (e'.symm_apply_apply s))
  exact h2 ▸ h1

end ComplementaryLemmas.TransferBimoduleRev

end
