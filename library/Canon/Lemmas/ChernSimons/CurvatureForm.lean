/-
The curvature of a unitary connection over the space of connections in a section.
-/
import Canon.ChernSimons.Classical.PrequantumBundle
import Canon.Lemmas.ChernSimons.PhaseTransport

/-!
# The curvature in a unit section

A unitary connection on a Hermitian line bundle over the connections of a surface bundle has a
one-form `θ` in a smooth unit section `e`, with `∇e = 2πi θ ⊗ e`, so its curvature is `2πi dθ`.  A
two-form is `i/2π` times the curvature, as it is read from the transports around squares, exactly
when it is `-dθ`.

## Main definitions

* `ChernSimons.IsConnectionForm`: the one-form of a connection in a section.

## Main results

* `ChernSimons.isUnitaryConnection_iff`: unitary connections are those with such a form.
* `ChernSimons.hasCurvatureForm_iff`: the two-form of the curvature is `-dθ`.
* `ChernSimons.HasCurvatureForm.unique`: it is unique.
-/

open Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

open SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] (P : SurfaceBundle I G)
  (L : P.Connection → Type) [∀ A, AddCommGroup (L A)] [∀ A, Module ℂ (L A)]
  (unit : ∀ A, Set (L A))
  (smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop)
  (R : ∀ (γ : ℝ → P.Connection) (a b : ℝ), (L (γ a) →ₗ[ℂ] L (γ b)) → Prop)

/-- In the smooth unit section `e` the connection with the parallel transports `R` is given by the
smooth one-form `θ`, that is `∇e = 2πi θ ⊗ e`. -/
structure IsConnectionForm (e : ∀ A, L A) (θ : P.Connection → P.Variation →ₗ[ℝ] ℝ) : Prop where
  mem_unit : ∀ A, e A ∈ unit A
  smooth_section : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), P.IsSmoothFamily γ → smooth V γ fun v => e (γ v)
  isSmoothOneForm : P.IsSmoothOneForm θ
  transport_iff : ∀ γ : ℝ → P.Connection, P.IsSmoothFamily γ → ∀ a b T, R γ a b T ↔
    ∃ d : ℝ → P.Variation, (∀ t, P.HasVariation γ t 1 (d t)) ∧
      T (e (γ a)) = Complex.exp (-2 * Real.pi * Complex.I *
        ((∫ t in a..b, θ (γ t) (d t) : ℝ) : ℂ)) • e (γ b)

variable {P L unit smooth R}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A unitary connection is one that has a one-form in some smooth unit section. -/
theorem isUnitaryConnection_iff :
    IsUnitaryConnection P L unit smooth R ↔ P.IsSmoothHermitianLineBundle L unit smooth ∧
      ∃ e θ, IsConnectionForm P L unit smooth R e θ := by
  refine and_congr_right fun _ => exists_congr fun e => exists_congr fun θ =>
    ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, fun V _ _ _ γ hγ => ?_, fun V _ _ _ γ d hγ hd =>
      (h₂ V γ d hγ hd).2, h₃⟩, fun h => ⟨h.mem_unit, fun V _ _ _ γ d hγ hd =>
      ⟨h.smooth_section V γ hγ, h.isSmoothOneForm V γ d hγ hd⟩, h.transport_iff⟩⟩
  obtain ⟨d, hd, -⟩ := exists_hasVariation hγ
  exact (h₂ V γ (fun v u => d v u) hγ hd).1

variable {e : ∀ A, L A} {θ : P.Connection → P.Variation →ₗ[ℝ] ℝ}
  {Ω : P.Connection → P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The section spans each line. -/
theorem IsConnectionForm.exists_eq_smul (hL : P.IsSmoothHermitianLineBundle L unit smooth)
    (h : IsConnectionForm P L unit smooth R e θ) (A : P.Connection) :
    e A ≠ 0 ∧ ∀ x : L A, ∃ c : ℂ, x = c • e A := by
  obtain ⟨h1, u, hu, hunit⟩ := hL.1 A
  obtain ⟨c, hc⟩ := hunit ▸ h.mem_unit A
  have he : e A ≠ 0 := hc ▸ smul_ne_zero (Circle.coe_ne_zero c) hu
  exact ⟨he, fun x => ((finrank_eq_one_iff_of_nonzero' (e A) he).1 h1 x).imp fun c hc => hc.symm⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- There is a transport along every smooth path. -/
theorem IsConnectionForm.exists_transport (hL : P.IsSmoothHermitianLineBundle L unit smooth)
    (h : IsConnectionForm P L unit smooth R e θ) {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ)
    {d : ℝ → P.Variation} (hd : ∀ t, P.HasVariation γ t 1 (d t)) (a b : ℝ) :
    ∃ T, R γ a b T ∧ T (e (γ a)) = Complex.exp (-2 * Real.pi * Complex.I *
      ((∫ t in a..b, θ (γ t) (d t) : ℝ) : ℂ)) • e (γ b) := by
  let B := FiniteDimensional.basisSingleton Unit (hL.1 (γ a)).1 (e (γ a))
    (h.exists_eq_smul hL (γ a)).1
  let c := Complex.exp (-2 * Real.pi * Complex.I * ((∫ t in a..b, θ (γ t) (d t) : ℝ) : ℂ))
  have hT : B.constr ℂ (fun _ => c • e (γ b)) (e (γ a)) = c • e (γ b) := by
    conv_lhs => rw [← show B () = e (γ a) from FiniteDimensional.basisSingleton_apply ..]
    exact B.constr_basis ℂ _ ()
  exact ⟨_, (h.transport_iff γ hγ a b _).2 ⟨d, hd, hT⟩, hT⟩

/-- A continuous function with integral values that vanishes at a point is zero. -/
theorem eq_zero_of_continuous_of_int {g : ℝ → ℝ} (hg : Continuous g) (hz : ∀ x, ∃ n : ℤ, g x = n)
    (h0 : g 0 = 0) (x : ℝ) : g x = 0 := by
  choose n hn using hz
  have hc : Continuous n := Int.isClosedEmbedding_coe_real.continuous_iff.2
    (by simpa only [Function.comp_def, ← hn] using hg)
  have h := PreconnectedSpace.constant inferInstance hc (x := x) (y := 0)
  rw [hn, h, ← hn, h0]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The variations of the lines of a square. -/
theorem hasVariation_lines {Γ : ℝ × ℝ → P.Connection} {D : ℝ × ℝ → ℝ × ℝ → P.Variation}
    (hD : ∀ z u, P.HasVariation Γ z u (D z u)) :
    (∀ u s, P.HasVariation (fun s => Γ (s, u)) s 1 (D (s, u) (1, 0))) ∧
      ∀ u t, P.HasVariation (fun t => Γ (u, t)) t 1 (D (u, t) (0, 1)) :=
  ⟨fun u s q w => by simpa using hD (s, u) ((1 : ℝ), (0 : ℝ)) q w,
    fun u t q w => by simpa using hD (u, t) ((0 : ℝ), (1 : ℝ)) q w⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The lines of a smooth square are smooth. -/
theorem isSmoothFamily_lines {Γ : ℝ × ℝ → P.Connection} (hΓ : P.IsSmoothFamily Γ) :
    (∀ u, P.IsSmoothFamily fun s => Γ (s, u)) ∧ ∀ u, P.IsSmoothFamily fun t => Γ (u, t) :=
  ⟨fun _ => hΓ.comp (contDiff_id.prodMk contDiff_const),
    fun _ => hΓ.comp (contDiff_const.prodMk contDiff_id)⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The transports around a square, in the section. -/
theorem IsConnectionForm.square (h : IsConnectionForm P L unit smooth R e θ)
    {Γ : ℝ × ℝ → P.Connection} (hΓ : P.IsSmoothFamily Γ) {D : ℝ × ℝ → ℝ × ℝ → P.Variation}
    (hD : ∀ z u, P.HasVariation Γ z u (D z u)) {Tb Tr Tl Tt}
    (hb : R (fun s => Γ (s, 0)) 0 1 Tb) (hr : R (fun t => Γ (1, t)) 0 1 Tr)
    (hl : R (fun t => Γ (0, t)) 0 1 Tl) (ht : R (fun s => Γ (s, 1)) 0 1 Tt) :
    Tr (Tb (e (Γ (0, 0)))) = Complex.exp (2 * Real.pi * Complex.I *
      ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        (fderiv ℝ (fun z => θ (Γ z) (D z (1, 0))) (s, t) (0, 1) -
          fderiv ℝ (fun z => θ (Γ z) (D z (0, 1))) (s, t) (1, 0)) : ℝ) : ℂ)) •
      Tt (Tl (e (Γ (0, 0)))) := by
  obtain ⟨hh, hv⟩ := hasVariation_lines hD
  obtain ⟨sh, sv⟩ := isSmoothFamily_lines hΓ
  obtain ⟨db, hdb, eb⟩ := (h.transport_iff _ (sh 0) _ _ _).1 hb
  obtain ⟨dr, hdr, er⟩ := (h.transport_iff _ (sv 1) _ _ _).1 hr
  obtain ⟨dl, hdl, el⟩ := (h.transport_iff _ (sv 0) _ _ _).1 hl
  obtain ⟨dt, hdt, et⟩ := (h.transport_iff _ (sh 1) _ _ _).1 ht
  obtain rfl : db = _ := funext fun s => (hdb s).unique (hh 0 s)
  obtain rfl : dr = _ := funext fun t => (hdr t).unique (hv 1 t)
  obtain rfl : dl = _ := funext fun t => (hdl t).unique (hv 0 t)
  obtain rfl : dt = _ := funext fun s => (hdt s).unique (hh 1 s)
  have hI := integral_curl (h.isSmoothOneForm _ Γ D hΓ hD (0, 1))
    (h.isSmoothOneForm _ Γ D hΓ hD (1, 0))
  rw [eb, el, map_smul, map_smul, er, et, smul_smul, smul_smul, smul_smul, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [← neg_sub (fderiv ℝ (fun z => θ (Γ z) (D z (0, 1))) _ _),
    intervalIntegral.integral_neg, hI]
  push_cast
  ring

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The form of the curvature, at the tangent vectors of a smooth family. -/
theorem HasCurvatureForm.apply_eq (hΩ : HasCurvatureForm P L unit smooth R Ω)
    (h : IsConnectionForm P L unit smooth R e θ) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ)
    {d : V → V →ₗ[ℝ] P.Variation} (hd : ∀ v u, P.HasVariation γ v u (d v u)) (v x y : V) :
    Ω (γ v) (d v x) (d v y) =
      fderiv ℝ (fun v' => θ (γ v') (d v' x)) v y - fderiv ℝ (fun v' => θ (γ v') (d v' y)) v x := by
  obtain ⟨⟨hL, -⟩, hc, hsq⟩ := hΩ
  let p (u v' : V) : ℝ := θ (γ v') (d v' u)
  have hp (u) : ContDiff ℝ ∞ (p u) := h.isSmoothOneForm V γ (fun v u => d v u) hγ hd u
  let k (v' : V) : ℝ := Ω (γ v') (d v' x) (d v' y)
  let k' (v' : V) : ℝ := fderiv ℝ (p x) v' y - fderiv ℝ (p y) v' x
  have hk : Continuous k := ((hc.2 V γ (fun v u => d v u) hγ hd).1 x y).continuous
  have hk' : Continuous k' := (((hp x).continuous_fderiv (by simp)).clm_apply continuous_const).sub
    (((hp y).continuous_fderiv (by simp)).clm_apply continuous_const)
  let r (ε : ℝ) (z : ℝ × ℝ) : V := v + ε • (z.1 • x + z.2 • y)
  have hr : Continuous fun q : ℝ × ℝ × ℝ => r q.1 q.2 := by fun_prop
  let J (f : V → ℝ) (ε : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f (r ε (s, t))
  have hJ : ∀ {f}, Continuous f → Continuous (J f) := fun {f} hf => by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) t => f (r q.1 (q.2, t))) ?_ _ _
    exact hf.comp (hr.comp (by fun_prop :
      Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)))
  have hint : ∀ ε, ∃ n : ℤ, ε ^ 2 * (J k ε - J k' ε) = n := fun ε => by
    let ℓ : ℝ × ℝ →L[ℝ] V := ε • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y)
    have hrd : ∀ z, HasFDerivAt (r ε) ℓ z := fun z => ℓ.hasFDerivAt.const_add v
    have hΓ : P.IsSmoothFamily (γ ∘ r ε) := hγ.comp (contDiff_const.add ℓ.contDiff)
    have hD : ∀ z u, P.HasVariation (γ ∘ r ε) z u (d (r ε z) (ℓ u)) := fun z u => by
      have e : ∀ t : ℝ, r ε (z + t • u) = r ε z + t • ℓ u := fun t => by
        change v + ℓ (z + t • u) = v + ℓ z + t • ℓ u
        rw [map_add, map_smul, add_assoc]
      simpa only [HasVariation, Function.comp_apply, e] using hd (r ε z) (ℓ u)
    have hq : ∀ u z w, fderiv ℝ (fun z => θ ((γ ∘ r ε) z) (d (r ε z) (ε • u))) z w =
        ε * fderiv ℝ (p u) (r ε z) (ℓ w) := fun u z w => by
      have h1 := (((hp u).differentiable (by simp) (r ε z)).hasFDerivAt.comp z
        (hrd z)).const_mul ε
      have e : (fun z => θ ((γ ∘ r ε) z) (d (r ε z) (ε • u))) = fun z => ε * (p u ∘ r ε) z :=
        funext fun z => by simp [p]
      rw [e, h1.fderiv]
      rfl
    obtain ⟨a, b, hab, hT⟩ := hsq _ hΓ
    obtain ⟨hh, hv⟩ := hasVariation_lines hD
    obtain ⟨sh, sv⟩ := isSmoothFamily_lines hΓ
    obtain ⟨Tb, hb, -⟩ := h.exists_transport hL (sh 0) (hh 0) 0 1
    obtain ⟨Tr, hr, -⟩ := h.exists_transport hL (sv 1) (hv 1) 0 1
    obtain ⟨Tl, hl, el⟩ := h.exists_transport hL (sv 0) (hv 0) 0 1
    obtain ⟨Tt, ht, et⟩ := h.exists_transport hL (sh 1) (hh 1) 0 1
    have hne : Tt (Tl (e ((γ ∘ r ε) (0, 0)))) ≠ 0 := by
      rw [el, map_smul, et, smul_smul]
      exact smul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
        (h.exists_eq_smul hL _).1
    have hexp := smul_left_injective ℂ hne
      ((hT Tb Tr Tl Tt hb hr hl ht _).symm.trans (h.square hΓ hD hb hr hl ht))
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have hx : ℓ (1, 0) = ε • x := by simp [ℓ]
    have hy : ℓ (0, 1) = ε • y := by simp [ℓ]
    have ha : ∀ z, a z = ε • d (r ε z) x := fun z => by
      rw [← map_smul, ← hx]
      exact (hab z).1.unique (hD z _)
    have hb : ∀ z, b z = ε • d (r ε z) y := fun z => by
      rw [← map_smul, ← hy]
      exact (hab z).2.unique (hD z _)
    simp only [hx, hy, hq] at hn
    simp only [ha, hb, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_sub,
      intervalIntegral.integral_const_mul] at hn
    refine ⟨n, Complex.ofReal_injective (mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_)⟩
    simp only [J, k, k', Function.comp_apply] at hn ⊢
    push_cast at hn ⊢
    linear_combination hn
  have h0 : ∀ ε, ε ^ 2 * (J k ε - J k' ε) = 0 :=
    eq_zero_of_continuous_of_int ((continuous_pow 2).mul ((hJ hk).sub (hJ hk'))) hint (by simp)
  have e : J k = J k' := (hJ hk).ext_on (dense_compl_singleton (0 : ℝ)) (hJ hk') fun ε hε =>
    sub_eq_zero.1 ((mul_eq_zero.1 (h0 ε)).resolve_left (pow_ne_zero 2 hε))
  simpa [J, r] using congrFun e 0

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- **The curvature in a section.** Let `∇` be a unitary connection with `∇e = 2πi θ ⊗ e` for a
smooth unit section `e`, so that its curvature is `2πi dθ`. Then `i/2π` times the curvature is the
two-form `Ω` if and only if `Ω = -dθ`. -/
theorem hasCurvatureForm_iff (hL : P.IsSmoothHermitianLineBundle L unit smooth)
    (h : IsConnectionForm P L unit smooth R e θ) :
    HasCurvatureForm P L unit smooth R Ω ↔ IsNegDerivative θ Ω := by
  refine ⟨fun hΩ => ⟨hΩ.2.1.1, fun V _ _ _ γ d hγ hd v x y => ?_⟩, fun hΩ =>
    ⟨isUnitaryConnection_iff.2 ⟨hL, e, θ, h⟩, hΩ.isClosedTwoForm h.isSmoothOneForm, fun Γ hΓ => ?_⟩⟩
  · obtain ⟨D, hD, -⟩ := exists_hasVariation hγ
    obtain rfl : d = fun v u => D v u := funext₂ fun v u => (hd v u).unique (hD v u)
    exact hΩ.apply_eq h hγ hD v x y
  · obtain ⟨D, hD, -⟩ := exists_hasVariation hΓ
    refine ⟨fun z => D z (1, 0), fun z => D z (0, 1), fun z => ⟨hD z _, hD z _⟩,
      fun Tb Tr Tl Tt hb hr hl ht σ => ?_⟩
    obtain ⟨c, rfl⟩ := (h.exists_eq_smul hL _).2 σ
    simp only [map_smul]
    rw [h.square hΓ hD hb hr hl ht, smul_comm]
    simp only [hΩ.2 _ Γ (fun z u => D z u) hΓ hD]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A unitary connection has at most one curvature. -/
theorem HasCurvatureForm.unique {Ω' : P.Connection → P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hΩ : HasCurvatureForm P L unit smooth R Ω) (hΩ' : HasCurvatureForm P L unit smooth R Ω') :
    Ω = Ω' := by
  obtain ⟨-, e, θ, h⟩ := isUnitaryConnection_iff.1 hΩ.1
  refine funext fun A => LinearMap.ext₂ fun a b => ?_
  obtain ⟨hs, hab⟩ := affineSquare_spec A a b
  obtain ⟨D, hD, -⟩ := exists_hasVariation hs
  have hA : affineSquare A a b (0, 0) = A := Subtype.ext (by simp [affineSquare])
  have key := (hΩ.apply_eq h hs hD (0, 0) (1, 0) (0, 1)).trans
    (hΩ'.apply_eq h hs hD (0, 0) (1, 0) (0, 1)).symm
  rwa [hA, (hD _ _).unique (hab (0, 0)).1, (hD _ _).unique (hab (0, 0)).2] at key

end ChernSimons
