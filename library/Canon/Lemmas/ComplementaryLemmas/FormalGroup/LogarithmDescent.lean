import Canon.RingTheory.FormalGroup.Logarithm

/-!
# One-dimensional formal group laws with a given logarithm

A series `f(X) ≡ X` modulo degree `2` is the logarithm of `f⁻¹(f(X) + f(Y))`. A formal group law
over a ring `K` whose coefficients lie in a subring `A` comes from a formal group law over `A`.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open FormalGroup

variable {K : Type*} [CommRing K]

/-- `f` is the logarithm of `F(X, Y) = f⁻¹(f(X) + f(Y))`. -/
theorem isLogarithm_ofLogarithm (f : PowerSeries K) (h0 : f.constantCoeff = 0)
    (h1 : PowerSeries.coeff 1 f = 1) : IsLogarithm (FGL.ofLogarithm f h0 h1).toFormalGroup f := by
  have hu : IsUnit (PowerSeries.coeff 1 f) := h1 ▸ isUnit_one
  let e : Iso (𝔾ₐ : FormalGroup K) (FGL.ofLogarithm f h0 h1).toFormalGroup :=
    FGL.transportIso ⟨𝔾ₐ⟩ (f.substInvOfIsUnit hu) (PowerSeries.constantCoeff_substInvOfIsUnit f hu)
      (by rw [PowerSeries.coeff_one_substInvOfIsUnit]; exact Units.isUnit _)
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' e.constantCoeff_inv
  have he : e.inv = f := by
    have h : e.hom.subst e.inv = PowerSeries.X := e.hom_subst_inv
    have h' : f.subst e.hom = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_right f h0 hu
    rw [← PowerSeries.subst_X (R := K) hs, ← h', PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' e.constantCoeff_hom) hs, h, PowerSeries.X_subst]
  have hX : HasSubst fun i : Fin 2 ↦ e.inv.subst (X i : MvPowerSeries (Fin 2) K) :=
    hasSubst_of_constantCoeff_zero fun i ↦
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ e.constantCoeff_inv
  have hmap := e.map_inv
  rw [𝔾ₐ_toPowerSeries, subst_add hX, subst_X hX, subst_X hX, he] at hmap
  exact ⟨h0, h1, hmap⟩

variable {A : Type*} [CommRing A] {φ : A →+* K}

/-- A formal group law over `K` with coefficients in the subring `A` comes from `A`. -/
theorem exists_fgl_map_eq (hφ : Function.Injective φ) (F : FGL K)
    (h : ∀ e, coeff e F.toFormalGroup.toPowerSeries ∈ φ.range) :
    ∃ G : FGL A, G.toFormalGroup.map φ = F.toFormalGroup := by
  obtain ⟨P, hP⟩ : ∃ P : MvPowerSeries (Fin 2) A,
      MvPowerSeries.map φ P = F.toFormalGroup.toPowerSeries :=
    ⟨fun e ↦ (h e).choose, MvPowerSeries.ext fun e ↦ (h e).choose_spec⟩
  have hinj {τ : Type} {a b : MvPowerSeries τ A}
      (h : MvPowerSeries.map φ a = MvPowerSeries.map φ b) : a = b :=
    MvPowerSeries.ext fun e ↦ hφ <| by rw [← coeff_map, ← coeff_map, h]
  have hP0 : constantCoeff P = 0 := hφ <| by
    rw [← constantCoeff_map, hP, F.toFormalGroup.zero_constantCoeff, map_zero]
  have hpair {τ : Type} (a b : MvPowerSeries τ A) :
      (fun i ↦ MvPowerSeries.map φ (![a, b] i)) = ![a.map φ, b.map φ] := by
    funext i
    fin_cases i <;> rfl
  let G : FormalGroup A :=
    { toPowerSeries := P
      zero_constantCoeff := hP0
      lin_coeff_X := hφ <| by rw [← coeff_map, hP, F.toFormalGroup.lin_coeff_X, map_one]
      lin_coeff_Y := hφ <| by rw [← coeff_map, hP, F.toFormalGroup.lin_coeff_Y, map_one]
      assoc := hinj <| by
        rw [map_subst (HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 hP0),
          map_subst (HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 hP0), hpair, hpair,
          map_subst .X_X, map_subst .X_X, hpair, hpair, hP]
        simp only [map_X]
        exact F.toFormalGroup.assoc }
  refine ⟨{ toFormalGroup := G, isComm := ⟨hinj ?_⟩ }, FormalGroup.ext hP⟩
  rw [map_subst .X_X, hpair, map_X, map_X]
  change MvPowerSeries.map φ P = subst _ (MvPowerSeries.map φ P)
  rw [hP]
  exact F.isComm.comm

/-- If the series `F(X, Y)` with `f(F(X, Y)) = f(X) + f(Y)` has its coefficients in `A`, then there
is a formal group law over `A` with logarithm `f`. -/
theorem exists_fgl_isLogarithm (hφ : Function.Injective φ) {f : PowerSeries K}
    (h0 : f.constantCoeff = 0) (h1 : PowerSeries.coeff 1 f = 1)
    (h : ∀ F : MvPowerSeries (Fin 2) K, constantCoeff F = 0 →
      f.subst F = f.subst (X 0 : MvPowerSeries (Fin 2) K) +
        f.subst (X 1 : MvPowerSeries (Fin 2) K) → ∀ e, coeff e F ∈ φ.range) :
    ∃ F : FGL A, IsLogarithm (F.toFormalGroup.map φ) f := by
  have hlog := isLogarithm_ofLogarithm f h0 h1
  obtain ⟨G, hG⟩ := exists_fgl_map_eq hφ (FGL.ofLogarithm f h0 h1)
    (h _ (FormalGroup.zero_constantCoeff _) hlog.2.2)
  exact ⟨G, hG ▸ hlog⟩

end ComplementaryLemmas.FunctionalEquation
