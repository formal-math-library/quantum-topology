import Canon.RingTheory.FormalGroup.FormalAModule.Height

/-!
# The formal `A`-module with a given logarithm

Let `F` be a formal group law over `B` with logarithm `f` over a ring `L ⊇ B`. If for every `a` in a
ring `A` acting on `B` the series `f⁻¹(a f(X))` has its coefficients in `B`, then these series make
`F` a formal `A`-module.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open FormalGroup (FGL IsLogarithm)

variable {L : Type*} [CommRing L] {f : PowerSeries L} {τ : Type*}

/-- A series without constant term is determined by its image under `f`, if `f(0) = 0` and
`f'(0) = 1`. -/
theorem eq_of_powerSeries_subst_eq (h0 : f.constantCoeff = 0) (h1 : PowerSeries.coeff 1 f = 1)
    {a b : MvPowerSeries τ L} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (h : f.subst a = f.subst b) : a = b := by
  have hu : IsUnit (PowerSeries.coeff 1 f) := h1 ▸ isUnit_one
  have key {c : MvPowerSeries τ L} (hc : constantCoeff c = 0) :
      (f.substInvOfIsUnit hu).subst (f.subst c) = c := by
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero hc
    rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' h0) hs,
      PowerSeries.subst_substInvOfIsUnit_left f h0 hu, PowerSeries.subst_X hs]
  rw [← key ha, h, key hb]

/-- If `f(0) = 0` and `f'(0) = 1`, then `f(φ)` is `φ` times a series with constant term `1`. -/
theorem exists_subst_eq_mul (h0 : f.constantCoeff = 0) (h1 : PowerSeries.coeff 1 f = 1)
    {φ : MvPowerSeries τ L} (hφ : constantCoeff φ = 0) :
    ∃ w : MvPowerSeries τ L, constantCoeff w = 1 ∧ f.subst φ = φ * w := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hφ
  obtain ⟨g, rfl⟩ := PowerSeries.X_dvd_iff.2 h0
  obtain ⟨k, hk⟩ : PowerSeries.X ∣ g - 1 := PowerSeries.X_dvd_iff.2 <| by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_succ_X_mul 0 g, h1, sub_self]
  refine ⟨g.subst φ, ?_, by rw [PowerSeries.subst_mul hs, PowerSeries.subst_X hs]⟩
  rw [eq_add_of_sub_eq hk, PowerSeries.subst_add hs, PowerSeries.subst_mul hs,
    PowerSeries.subst_X hs, map_add, map_mul, hφ, zero_mul, zero_add,
    ← PowerSeries.coe_substAlgHom hs, map_one, map_one]

/-- `f(F(a, b)) = f(a) + f(b)`, if `f` is a logarithm of `F`. -/
theorem subst_subst_pair {F : FormalGroup L} (hF : IsLogarithm F f) {a b : MvPowerSeries τ L}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    f.subst (F.toPowerSeries.subst ![a, b]) = f.subst a + f.subst b := by
  have hs : HasSubst ![a, b] := hasSubst_of_constantCoeff_zero fun i ↦ by
    fin_cases i
    exacts [ha, hb]
  have hX (i : Fin 2) : HasSubst fun _ : Unit ↦ (X i : MvPowerSeries (Fin 2) L) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X i
  have h := congrArg (subst ![a, b]) hF.2.2
  rw [subst_add hs, PowerSeries.subst, PowerSeries.subst, PowerSeries.subst,
    subst_comp_subst_apply (hX 0) hs, subst_comp_subst_apply (hX 1) hs, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero fun _ ↦ F.zero_constantCoeff) hs] at h
  simp only [subst_X hs] at h
  exact h

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra B L]

/-- A formal group law over `B` with logarithm `f` over `L ⊇ B` is a formal `A`-module with
`[a](X) = f⁻¹(a f(X))`, if these series have their coefficients in `B`. -/
theorem exists_formalAModule (hinj : Function.Injective (algebraMap B L)) {F : FGL B}
    (hF : IsLogarithm (F.toFormalGroup.map (algebraMap B L)) f)
    (h : ∀ a : A, ∃ g : PowerSeries B, g.constantCoeff = 0 ∧
      f.subst (PowerSeries.map (algebraMap B L) g) =
        PowerSeries.C (algebraMap B L (algebraMap A B a)) * f) :
    ∃ M : FormalAModule A B, M.law = F ∧ M.IsALogarithm f := by
  choose g hg0 hg using h
  have h0 := hF.1
  have hF0 := F.toFormalGroup.zero_constantCoeff
  have hinj' {τ : Type} {a b : MvPowerSeries τ B} (ha : constantCoeff a = 0)
      (hb : constantCoeff b = 0) (h : f.subst (MvPowerSeries.map (algebraMap B L) a) =
        f.subst (MvPowerSeries.map (algebraMap B L) b)) : a = b := by
    have := eq_of_powerSeries_subst_eq h0 hF.2.1 (by rw [constantCoeff_map, ha, map_zero])
      (by rw [constantCoeff_map, hb, map_zero]) h
    exact MvPowerSeries.ext fun e ↦ hinj <| by rw [← coeff_map, ← coeff_map, this]
  have hgs (a : A) {τ : Type} {b : MvPowerSeries τ B} (hb : constantCoeff b = 0) :
      f.subst (MvPowerSeries.map (algebraMap B L) ((g a).subst b)) =
        C (algebraMap B L (algebraMap A B a)) * f.subst (MvPowerSeries.map (algebraMap B L) b) := by
    have hs : PowerSeries.HasSubst (MvPowerSeries.map (algebraMap B L) b) :=
      .of_constantCoeff_zero <| by rw [constantCoeff_map, hb, map_zero]
    have hs' : PowerSeries.HasSubst (PowerSeries.map (algebraMap B L) (g a)) :=
      .of_constantCoeff_zero' <| by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, map_zero]
    rw [PowerSeries.map_subst (.of_constantCoeff_zero hb), ← PowerSeries.subst_comp_subst_apply hs'
      hs, hg, PowerSeries.subst_mul hs, PowerSeries.subst_C]
  have hFs {τ : Type} {a b : MvPowerSeries τ B} (ha : constantCoeff a = 0)
      (hb : constantCoeff b = 0) : f.subst (MvPowerSeries.map (algebraMap B L)
        (F.toFormalGroup.toPowerSeries.subst ![a, b])) =
      f.subst (MvPowerSeries.map (algebraMap B L) a) +
        f.subst (MvPowerSeries.map (algebraMap B L) b) := by
    rw [map_subst (hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i; exacts [ha, hb]),
      ← subst_subst_pair hF (by rw [constantCoeff_map, ha, map_zero])
        (by rw [constantCoeff_map, hb, map_zero])]
    congr 2
    funext i
    fin_cases i <;> rfl
  have hFs0 {τ : Type} {a b : MvPowerSeries τ B} (ha : constantCoeff a = 0)
      (hb : constantCoeff b = 0) :
      constantCoeff (F.toFormalGroup.toPowerSeries.subst ![a, b]) = 0 :=
    constantCoeff_subst_eq_zero
      (hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i; exacts [ha, hb])
      (fun i ↦ by fin_cases i; exacts [ha, hb]) hF0
  let M : FormalAModule A B :=
    { law := F
      smul := g
      constantCoeff_smul := hg0
      smul_map_add := fun a ↦ by
        have hX (i : Fin 2) : constantCoeff ((g a).subst (X i : MvPowerSeries (Fin 2) B)) = 0 :=
          PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ (hg0 a)
        have hpair : (fun i ↦ (g a).subst (X i : MvPowerSeries (Fin 2) B)) =
            ![(g a).subst (X 0), (g a).subst (X 1)] := funext fun i ↦ by fin_cases i <;> rfl
        rw [hpair]
        refine hinj' (PowerSeries.constantCoeff_subst_eq_zero hF0 _ (hg0 a)) (hFs0 (hX 0) (hX 1)) ?_
        rw [hgs a hF0, hFs (hX 0) (hX 1), hgs a (constantCoeff_X _), hgs a (constantCoeff_X _),
          ← mul_add, map_X, map_X]
        exact congrArg _ hF.2.2
      smul_add := fun a b ↦ hinj' (hg0 _) (hFs0 (hg0 a) (hg0 b)) <| by
        rw [hFs (hg0 a) (hg0 b)]
        refine (hg _).trans ?_
        rw [map_add, map_add, map_add, add_mul, ← hg, ← hg]
        rfl
      smul_mul := fun a b ↦ hinj' (hg0 _)
        (PowerSeries.constantCoeff_subst_eq_zero (hg0 b) _ (hg0 a)) <| by
        rw [hgs a (hg0 b)]
        refine (hg _).trans ?_
        rw [map_mul, map_mul, map_mul, mul_assoc, ← hg]
        rfl
      smul_one := hinj' (hg0 _) PowerSeries.constantCoeff_X <| by
        refine (hg _).trans ?_
        rw [map_one, map_one, map_one, one_mul]
        exact ((congrArg (PowerSeries.subst · f) (PowerSeries.map_X _)).trans
          (PowerSeries.X_subst f)).symm
      coeff_one_smul := fun a ↦ hinj <| by
        have hφ : (PowerSeries.map (algebraMap B L) (g a)).constantCoeff = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
            PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, map_zero]
        obtain ⟨w, hw, hfw⟩ := exists_subst_eq_mul h0 hF.2.1 hφ
        have hw' : PowerSeries.constantCoeff w = 1 := hw
        have h := congrArg (PowerSeries.coeff 1) ((hg a).symm.trans hfw)
        rw [PowerSeries.coeff_C_mul, hF.2.1, mul_one, PowerSeries.coeff_one_mul, hφ, hw', mul_one,
          mul_zero, add_zero, PowerSeries.coeff_map] at h
        exact h.symm }
  exact ⟨M, rfl, hF, hg⟩

end ComplementaryLemmas.FunctionalEquation
