import Canon.RingTheory.FormalGroup.Groupoid
import Canon.RingTheory.FormalGroup.Lazard
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The Lazard ring and the universal isomorphism of formal group laws

Ring maps out of the Lazard ring `L` correspond to commutative formal group laws. Adjoin to `L` the
coefficients of a power series `b₀ x + b₁ x² + ⋯` and an inverse of `b₀`. Ring maps out of the new
ring correspond to isomorphisms of commutative formal group laws.
-/

noncomputable section

open FormalGroup CategoryTheory MvPowerSeries

namespace ComplementaryLemmas.UniversalIsomorphism

universe u

variable {R : Type u} [CommRing R]

section Lazard

/-- With the other variable set to zero, a power series in two variables keeps the coefficients of
the powers of the remaining one. -/
theorem coeff_subst_single_X (P : MvPowerSeries (Fin 2) R) (i : Fin 2) (n : ℕ) :
    PowerSeries.coeff n (P.subst (Pi.single i (PowerSeries.X : PowerSeries R))) =
      coeff (Finsupp.single i n) P := by
  have hs : HasSubst (Pi.single i (PowerSeries.X : PowerSeries R)) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      rcases eq_or_ne j i with rfl | h
      · rw [Pi.single_eq_same]; exact PowerSeries.constantCoeff_X
      · rw [Pi.single_eq_of_ne h, map_zero]
  have hp (d : Fin 2 →₀ ℕ) (h : ∀ j ≠ i, d j = 0) :
      (d.prod fun j e ↦ (Pi.single i (PowerSeries.X : PowerSeries R) : Fin 2 → _) j ^ e) =
        PowerSeries.X ^ d i := by
    rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Finset.prod_eq_single i
      (fun j _ hj ↦ by rw [h j hj, pow_zero]) (fun hi ↦ (hi (Finset.mem_univ i)).elim),
      Pi.single_eq_same]
  rw [PowerSeries.coeff, coeff_subst hs, finsum_eq_single _ (Finsupp.single i n)]
  · rw [hp _ fun j hj ↦ Finsupp.single_eq_of_ne hj, Finsupp.single_eq_same, ← PowerSeries.coeff,
      PowerSeries.coeff_X_pow_self, smul_eq_mul, mul_one]
  · intro d hd
    by_cases h : ∀ j ≠ i, d j = 0
    · rw [hp d h, ← PowerSeries.coeff, PowerSeries.coeff_X_pow, if_neg, smul_zero]
      rintro rfl
      exact hd (Finsupp.ext fun j ↦ by
        rcases eq_or_ne j i with rfl | hj
        · rw [Finsupp.single_eq_same]
        · rw [h j hj, Finsupp.single_eq_of_ne hj])
    · push Not at h
      obtain ⟨j, hj, hdj⟩ := h
      rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [Pi.single_eq_of_ne hj, zero_pow hdj]), map_zero, smul_zero]

/-- The pure powers of one variable in a formal group law `F(x, y) = x + y + ⋯`. -/
theorem coeff_single (F : FormalGroup R) (i : Fin 2) (n : ℕ) :
    coeff (Finsupp.single i n) F.toPowerSeries = if n = 1 then 1 else 0 := by
  rw [← coeff_subst_single_X, ← PowerSeries.coeff_X]
  congr 1
  fin_cases i
  · refine Eq.trans (congrArg (subst · F.toPowerSeries) (funext fun j ↦ ?_)) F.Xzero_eq_X
    fin_cases j <;> rfl
  · refine Eq.trans (congrArg (subst · F.toPowerSeries) (funext fun j ↦ ?_)) F.zeroX_eq_X
    fin_cases j <;> rfl

/-- The values `a_{ij} ↦` coefficient of `xⁱ yʲ` in `F`. -/
def lawCoeff (F : FormalGroup R) : MvPolynomial LazardIndex ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) fun e ↦ coeff e.1 F.toPowerSeries

/-- These values carry the generic series to `F`. -/
theorem map_lawCoeff (F : FormalGroup R) : lazardSeries.map (lawCoeff F) = F.toPowerSeries := by
  ext e
  rw [coeff_map, coeff_apply, lazardSeries]
  split_ifs with h h'
  · exact MvPolynomial.eval₂Hom_X' _ _ _
  · rw [map_one]
    rcases h' with rfl | rfl <;> rw [coeff_single, if_pos rfl]
  · rw [map_zero]
    obtain ⟨i, n, rfl⟩ : ∃ i n, e = Finsupp.single i n := by
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h
      · exact ⟨1, e 1, Finsupp.ext fun j ↦ by fin_cases j <;> simp [h]⟩
      · exact ⟨0, e 0, Finsupp.ext fun j ↦ by fin_cases j <;> simp [h]⟩
    rw [coeff_single, if_neg]
    rintro rfl
    fin_cases i
    · exact h' (.inl rfl)
    · exact h' (.inr rfl)

/-- The relations of the Lazard ring hold among the coefficients of a commutative formal group
law. -/
theorem lazardIdeal_le_ker (F : FormalGroup R) [F.IsComm] :
    lazardIdeal ≤ RingHom.ker (lawCoeff F) := by
  have h0 : constantCoeff lazardSeries = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_apply, lazardSeries]
    simp [eq_comm (a := (0 : Fin 2 →₀ ℕ))]
  have hv {τ : Type} (a b : MvPowerSeries τ (MvPolynomial LazardIndex ℤ)) :
      (fun i ↦ (![a, b] i).map (lawCoeff F)) = ![a.map (lawCoeff F), b.map (lawCoeff F)] :=
    funext fun i ↦ by fin_cases i <;> rfl
  refine Ideal.span_le.mpr ?_
  rintro _ (⟨e, rfl⟩ | ⟨e, rfl⟩) <;>
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero, ← coeff_map, ← coeff_map]
  · rw [map_subst (HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 h0),
      map_subst (HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 h0), hv, hv,
      map_subst HasSubst.X_X, map_subst HasSubst.X_X, hv, hv]
    simp only [map_X, map_lawCoeff, F.assoc]
  · rw [map_subst HasSubst.X_X, hv]
    simp only [map_X, map_lawCoeff]
    exact congrArg (coeff e) (FormalGroup.IsComm.comm (F := F))

/-- The ring map out of the Lazard ring that classifies a commutative formal group law. -/
def classify (G : FGL R) : LazardRing →+* R :=
  Ideal.Quotient.lift lazardIdeal (lawCoeff G.toFormalGroup) fun _ ha ↦
    lazardIdeal_le_ker G.toFormalGroup ha

/-- Formal group laws with the same power series are equal. -/
theorem ext_toPowerSeries {F G : FGL R}
    (h : F.toFormalGroup.toPowerSeries = G.toFormalGroup.toPowerSeries) : F = G := by
  obtain ⟨⟨F, _, _, _, _⟩, _⟩ := F
  obtain ⟨⟨G, _, _, _, _⟩, _⟩ := G
  cases h
  rfl

/-- The classifying map of `G` carries the universal law to `G`. -/
theorem baseChange_classify (G : FGL R) : (FGL.baseChange (classify G)).obj ⟨universal⟩ = G :=
  ext_toPowerSeries <| (MvPowerSeries.map_map _ _ _).trans (map_lawCoeff G.toFormalGroup)

/-- A ring map out of the Lazard ring is determined by the law to which it carries the universal
law. -/
theorem classify_baseChange (φ : LazardRing →+* R) :
    classify ((FGL.baseChange φ).obj ⟨universal⟩) = φ := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun e ↦ ?_)
  refine (MvPolynomial.eval₂Hom_X' _ _ _).trans (congrArg (fun a ↦ φ (Ideal.Quotient.mk _ a)) ?_)
  rw [coeff_apply, lazardSeries, dif_pos e.2]

/-- **Lazard.** Over every commutative ring, every commutative formal group law is the image of the
universal law under exactly one ring map. -/
theorem existsUnique_baseChange_universal (G : FGL R) :
    ∃! φ : LazardRing →+* R, (FGL.baseChange φ).obj ⟨universal⟩ = G :=
  ⟨classify G, baseChange_classify G, fun φ h ↦ by rw [← h, classify_baseChange]⟩

end Lazard

section Isomorphism

/-- The linear coefficient of an isomorphism of formal group laws is a unit. -/
theorem isUnit_coeff_one_hom {F G : FormalGroup R} (e : Iso F G) :
    IsUnit (PowerSeries.coeff 1 e.hom) := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' e.constantCoeff_hom
  obtain ⟨h, hh⟩ := PowerSeries.X_dvd_iff.mpr e.constantCoeff_hom
  obtain ⟨i, hi⟩ := PowerSeries.X_dvd_iff.mpr e.constantCoeff_inv
  have h1 := congrArg (PowerSeries.coeff 1) e.inv_subst_hom
  rw [hi, PowerSeries.subst_mul hs, PowerSeries.subst_X hs, hh, mul_assoc,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one_X, PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul] at h1
  rw [hh, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
  exact IsUnit.of_mul_eq_one _ h1

/-- The source and the power series of an isomorphism of formal group laws determine its target. -/
theorem target_eq {F F' G G' : FGL R} (g : F ⟶ G) (g' : F' ⟶ G') (hF : F = F')
    (h : Iso.hom g = Iso.hom g') : G = G' := by
  subst hF
  refine ext_toPowerSeries ?_
  have hX : Iso.hom (Groupoid.inv g ≫ g') = PowerSeries.X :=
    (congrArg (PowerSeries.subst (Iso.inv g)) h.symm).trans (Iso.hom_subst_inv g)
  have := Iso.map_hom (Groupoid.inv g ≫ g')
  rw [hX, PowerSeries.subst_X (.of_constantCoeff_zero G.toFormalGroup.zero_constantCoeff)] at this
  simp_rw [PowerSeries.subst_X (PowerSeries.HasSubst.X _)] at this
  exact this.trans (congrFun subst_self _)

/-- The ring `L[b₀, b₁, …][b₀⁻¹]` over the Lazard ring `L`. -/
abbrev IsoRing : Type := Localization.Away (MvPolynomial.X 0 : MvPolynomial ℕ LazardRing)

/-- The inclusion `L → L[b₀, b₁, …][b₀⁻¹]`. It classifies the source of the universal
isomorphism. -/
def ηL : LazardRing →+* IsoRing :=
  (algebraMap (MvPolynomial ℕ LazardRing) IsoRing).comp MvPolynomial.C

/-- The power series `b₀ x + b₁ x² + ⋯`. -/
def series : PowerSeries IsoRing :=
  PowerSeries.X * PowerSeries.mk fun n ↦ algebraMap (MvPolynomial ℕ LazardRing) IsoRing (.X n)

/-- The series `b₀ x + b₁ x² + ⋯` has no constant term. -/
theorem constantCoeff_series : series.constantCoeff = 0 := by
  rw [series, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- The coefficient of `xⁿ⁺¹` in `b₀ x + b₁ x² + ⋯` is `bₙ`. -/
theorem coeff_series (n : ℕ) : PowerSeries.coeff (n + 1) series =
    algebraMap (MvPolynomial ℕ LazardRing) IsoRing (.X n) := by
  rw [series, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

/-- The linear coefficient `b₀` of `b₀ x + b₁ x² + ⋯` is a unit. -/
theorem isUnit_coeff_one_series : IsUnit (PowerSeries.coeff 1 series) := by
  rw [coeff_series]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- The universal law over `L[b₀, b₁, …][b₀⁻¹]`, moved along `b₀ x + b₁ x² + ⋯`. -/
def target : FGL IsoRing :=
  ((FGL.baseChange ηL).obj ⟨universal⟩).transport series constantCoeff_series
    isUnit_coeff_one_series

/-- The ring map `L → L[b₀, b₁, …][b₀⁻¹]` that classifies the target of the universal
isomorphism. -/
def ηR : LazardRing →+* IsoRing :=
  classify target

/-- The universal isomorphism of commutative formal group laws, with power series
`b₀ x + b₁ x² + ⋯`. -/
def iso : (FGL.baseChange ηL).obj ⟨universal⟩ ⟶ (FGL.baseChange ηR).obj ⟨universal⟩ :=
  ((FGL.baseChange ηL).obj ⟨universal⟩).transportIso series constantCoeff_series
    isUnit_coeff_one_series ≫ eqToHom (baseChange_classify target).symm

/-- Identification of the target with an equal law does not change the power series. -/
theorem hom_comp_eqToHom {F G G' : FGL R} (g : F ⟶ G) (h : G = G') :
    Iso.hom (g ≫ eqToHom h) = Iso.hom g := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- The power series of the universal isomorphism. -/
theorem hom_iso : Iso.hom iso = series :=
  hom_comp_eqToHom _ _

variable {G G' : FGL R} (g : G ⟶ G')

/-- The ring map out of `L[b₀, b₁, …]` that classifies the source and the coefficients of an
isomorphism. -/
def isoCoeff : MvPolynomial ℕ LazardRing →+* R :=
  MvPolynomial.eval₂Hom (classify G) fun n ↦ PowerSeries.coeff (n + 1) (Iso.hom g)

/-- The ring map that classifies an isomorphism of commutative formal group laws. -/
def classifyIso : IsoRing →+* R :=
  IsLocalization.Away.lift (MvPolynomial.X 0 : MvPolynomial ℕ LazardRing) (g := isoCoeff g) <| by
    rw [isoCoeff, MvPolynomial.eval₂Hom_X']
    exact isUnit_coeff_one_hom g

/-- The classifying map of an isomorphism restricts to the classifying map of its source. -/
theorem classifyIso_comp_ηL : (classifyIso g).comp ηL = classify G := by
  rw [classifyIso, ηL, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp]
  exact RingHom.ext fun a ↦ MvPolynomial.eval₂Hom_C _ _ a

/-- The classifying map of an isomorphism sends `bₙ` to its coefficient at `xⁿ⁺¹`. -/
theorem map_classifyIso_hom_iso : PowerSeries.map (classifyIso g) (Iso.hom iso) = Iso.hom g := by
  ext n
  rw [hom_iso, PowerSeries.coeff_map]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_series, map_zero]
    exact (PowerSeries.coeff_zero_eq_constantCoeff_apply (Iso.hom g) ▸ Iso.constantCoeff_hom g).symm
  · rw [coeff_series, classifyIso, IsLocalization.Away.lift_eq]
    exact MvPolynomial.eval₂Hom_X' _ _ _

/-- Base change along a composite of ring maps. -/
theorem baseChange_comp {S T : Type*} [CommRing S] [CommRing T] (ψ : S →+* T) (φ : R →+* S)
    (F : FGL R) : (FGL.baseChange (ψ.comp φ)).obj F =
      (FGL.baseChange ψ).obj ((FGL.baseChange φ).obj F) :=
  ext_toPowerSeries (MvPowerSeries.map_map φ ψ F.toFormalGroup.toPowerSeries).symm

/-- **The universal isomorphism.** Over every commutative ring, every isomorphism `g : G → G'` of
commutative formal group laws is the image of the universal one under exactly one ring map. -/
theorem existsUnique_baseChange_iso :
    ∃! φ : IsoRing →+* R, (FGL.baseChange (φ.comp ηL)).obj ⟨universal⟩ = G ∧
      (FGL.baseChange (φ.comp ηR)).obj ⟨universal⟩ = G' ∧
      PowerSeries.map φ (Iso.hom iso) = Iso.hom g := by
  have hL : (FGL.baseChange ((classifyIso g).comp ηL)).obj ⟨universal⟩ = G := by
    rw [classifyIso_comp_ηL, baseChange_classify]
  refine ⟨classifyIso g, ⟨hL, ?_, map_classifyIso_hom_iso g⟩, fun φ ⟨h, _, hφ⟩ ↦ ?_⟩
  · rw [baseChange_comp] at hL ⊢
    exact target_eq ((FGL.baseChange (classifyIso g)).map iso) g hL (map_classifyIso_hom_iso g)
  · refine IsLocalization.ringHom_ext
      (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial ℕ LazardRing)) ?_
    refine MvPolynomial.ringHom_ext' ?_ fun n ↦ ?_
    · rw [RingHom.comp_assoc, RingHom.comp_assoc]
      exact (existsUnique_baseChange_universal G).unique h hL
    · have := congrArg (PowerSeries.coeff (n + 1)) (hφ.trans (map_classifyIso_hom_iso g).symm)
      rwa [hom_iso, PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_series] at this

end Isomorphism

end ComplementaryLemmas.UniversalIsomorphism
