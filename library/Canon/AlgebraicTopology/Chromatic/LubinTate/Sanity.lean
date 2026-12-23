import Canon.AlgebraicTopology.Chromatic.LubinTate

noncomputable section

universe u v

open CategoryTheory IsLocalRing FormalGroup

namespace FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `[m]_F(x)` has no constant term. -/
theorem constantCoeff_nSeries (F : FormalGroup R) (m : ℕ) : (F.nSeries m).constantCoeff = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ha : ∀ i, MvPowerSeries.constantCoeff (![F.nSeries m, PowerSeries.X] i) = 0 := by
      intro i; fin_cases i
      · exact ih
      · exact PowerSeries.constantCoeff_X
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero ha) ha F.zero_constantCoeff

/-- `[m]_{φ_* F} = φ_* [m]_F`. -/
theorem nSeries_map (F : FormalGroup R) (φ : R →+* S) (m : ℕ) :
    (F.map φ).nSeries m = PowerSeries.map φ (F.nSeries m) := by
  induction m with
  | zero => exact (map_zero _).symm
  | succ m ih =>
    have ha : MvPowerSeries.HasSubst ![F.nSeries m, PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        · exact constantCoeff_nSeries F m
        · exact PowerSeries.constantCoeff_X
    show MvPowerSeries.subst ![(F.map φ).nSeries m, PowerSeries.X] (F.map φ).toPowerSeries = _
    rw [ih]
    change _ = MvPowerSeries.map φ
      (MvPowerSeries.subst ![F.nSeries m, PowerSeries.X] F.toPowerSeries)
    rw [MvPowerSeries.map_subst ha]
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact (MvPowerSeries.map_X φ ()).symm

/-- Height is preserved by base change. -/
theorem hasHeight_map {F : FormalGroup R} {p : ℕ} [Fact p.Prime] [CharP R p] [CharP S p]
    (φ : R →+* S) {m : ℕ} (h : F.HasHeight p m) : (F.map φ).HasHeight p m :=
  ⟨fun k hk ↦ by rw [nSeries_map, PowerSeries.coeff_map, h.1 k hk, map_zero],
    by rw [nSeries_map, PowerSeries.coeff_map]; exact h.2.map φ⟩

/-- Over a nontrivial ring, a formal group law has at most one height. -/
theorem hasHeight_unique [Nontrivial R] {F : FormalGroup R} {p : ℕ} [hp : Fact p.Prime] [CharP R p]
    {a b : ℕ} (ha : F.HasHeight p a) (hb : F.HasHeight p b) : a = b := by
  have key : ∀ {a b : ℕ}, F.HasHeight p a → F.HasHeight p b → ¬ a < b := fun ha hb hab ↦ by
    have h0 := hb.1 _ (Nat.pow_lt_pow_right hp.out.one_lt hab)
    have h2 := ha.2
    rw [h0] at h2
    exact not_isUnit_zero h2
  exact le_antisymm (not_lt.1 (key hb ha)) (not_lt.1 (key ha hb))

/-- `[m]_{𝔾ₐ}(x) = m x`. -/
theorem nSeries_𝔾ₐ (m : ℕ) : (𝔾ₐ (R := R)).nSeries m = (m : PowerSeries R) * PowerSeries.X := by
  induction m with
  | zero => simp [nSeries]
  | succ m ih =>
    have ha : MvPowerSeries.HasSubst ![(𝔾ₐ (R := R)).nSeries m, PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        · exact constantCoeff_nSeries _ m
        · exact PowerSeries.constantCoeff_X
    show MvPowerSeries.subst ![(𝔾ₐ (R := R)).nSeries m, PowerSeries.X]
      (𝔾ₐ (R := R)).toPowerSeries = _
    rw [𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add ha, MvPowerSeries.subst_X ha,
      MvPowerSeries.subst_X ha]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ih]
    push_cast
    ring

/-- `[m](x) = m x + O(x²)`: the coefficient of `x` in `[m](x)` is `m`. -/
theorem coeff_one_nSeries {R : Type*} [CommRing R] (F : FormalGroup R) (m : ℕ) :
    PowerSeries.coeff 1 (F.nSeries m) = m := by
  induction m with
  | zero => rw [FormalGroup.nSeries]; simp
  | succ m ih =>
    rw [FormalGroup.nSeries]
    set a : Fin 2 → PowerSeries R := ![F.nSeries m, PowerSeries.X] with ha_def
    have ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0 := by
      intro i; fin_cases i
      · exact constantCoeff_nSeries F m
      · exact PowerSeries.constantCoeff_X
    have hdvd : ∀ i, PowerSeries.X ∣ a i := fun i =>
      PowerSeries.X_dvd_iff.mpr (ha i)
    change MvPowerSeries.coeff (Finsupp.single () 1) _ = _
    rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)]
    have hne : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
      intro h
      have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
      simp at this
    rw [finsum_eq_sum_of_support_subset (s := {Finsupp.single 0 1, Finsupp.single 1 1}) _ ?_]
    · rw [Finset.sum_pair hne, F.lin_coeff_X, F.lin_coeff_Y,
        Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
      simp only [one_smul, pow_one, ha_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      change PowerSeries.coeff 1 (F.nSeries m) + PowerSeries.coeff 1 PowerSeries.X = _
      rw [ih, PowerSeries.coeff_one_X]
      push_cast; ring
    · intro d hd
      by_contra hmem
      apply hd
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hmem
      by_cases h0 : d = 0
      · subst h0
        simp [F.zero_constantCoeff]
      · have hdeg : 2 ≤ d 0 + d 1 := by
          by_contra hlt
          rcases (by omega : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1))
            with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩
          · exact h0 (by ext i; fin_cases i <;> simp [e0, e1])
          · exact hmem.1 (by ext i; fin_cases i <;> simp [e0, e1])
          · exact hmem.2 (by ext i; fin_cases i <;> simp [e0, e1])
        obtain ⟨b0, hb0⟩ := hdvd 0
        obtain ⟨b1, hb1⟩ := hdvd 1
        beta_reduce
        rw [Finsupp.prod_fintype d (fun s e => a s ^ e) (fun _ => pow_zero _), Fin.prod_univ_two,
          hb0, hb1, mul_pow, mul_pow,
          mul_mul_mul_comm, ← pow_add]
        change _ • PowerSeries.coeff 1 (PowerSeries.X ^ (d 0 + d 1) * _) = 0
        rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero]

/-- `FG` is covariant in rings: `φ : R → S` gives `(R, G) → (S, φ^*G)`.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
theorem FGPair.nonempty_hom_baseChange {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : FGL R) : Nonempty ((⟨R, G⟩ : FGPair.{u}) ⟶ ⟨S, (FGL.baseChange φ).obj G⟩) :=
  ⟨⟨φ, 𝟙 _⟩⟩

/-- There is no morphism `(ℤ/2, G) → (ℤ, G')` in `FG`: there is no ring map `ℤ/2 → ℤ`.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
theorem FGPair.isEmpty_hom_zmod_int (G : FGL (ZMod 2)) (G' : FGL ℤ) :
    IsEmpty ((⟨ZMod 2, G⟩ : FGPair.{0}) ⟶ ⟨ℤ, G'⟩) := ⟨fun f ↦ by
  have h := map_natCast (FGPair.Hom.ringHom f) 2
  rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero] at h
  norm_num at h⟩

/-- The additive formal group over `𝔽_p` (infinite height) is not an object of `FG^pf`.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
theorem FGPair.not_perfectFiniteHeight_𝔾ₐ (p : ℕ) [Fact p.Prime] :
    ¬ FGPair.perfectFiniteHeight.{0} ⟨ZMod p, ⟨𝔾ₐ⟩⟩ := by
  rintro ⟨-, q, _, _, -, m, -, hu⟩
  rw [nSeries_𝔾ₐ, ← map_natCast (PowerSeries.C : ZMod p →+* PowerSeries (ZMod p)) q,
    CharP.cast_eq_zero, map_zero, zero_mul, map_zero] at hu
  exact not_isUnit_zero hu

/-- Every object of Rezk's `FG p n` lies in `FG^pf`.
Catalogue: ht-def-category-of-formal-groups-fg-and-its-subcategory-fg-pf-of-fi. -/
theorem FG.perfectFiniteHeight {p n : ℕ} [Fact p.Prime] (X : FG.{u} p n) :
    FGPair.perfectFiniteHeight.{u} ⟨X.k, X.Γ⟩ :=
  (FG.toFGPerfect.obj (Opposite.op X)).property

end FormalGroup
