import Canon.Lemmas.ComplementaryLemmas.FormalGroup.UniversalCurve
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.UniversalPresentation

/-!
# The Frobenius operator and the `q`-typification through a logarithm

Let `A` be a discrete valuation ring with finite residue field of `q` elements and field of
fractions `K`. If the formal `A`-module `(F, ρ_F)` over `R` is the image of one over `B ⊂ L` with
logarithm `g` over the `K`-algebra `L`, then the operators `f_π` and `e^q` on the curves of `F`,
defined through the universal formal `A`-module, are given by the logarithm `g`.
-/

noncomputable section

open Finset MvPowerSeries IsLocalRing

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule

section Transform

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} {f : Fin m → MvPowerSeries (Fin m) R}
  {γ : Fin m → PowerSeries R} {c : ℕ → R} {s : ℕ → ℕ}

/-- The series `Σ c_n x_{s(n)} tⁿ` for `f(γ(t)) = Σ x_n tⁿ`. -/
def logTransform (f : Fin m → MvPowerSeries (Fin m) R) (c : ℕ → R) (s : ℕ → ℕ)
    (γ : Fin m → PowerSeries R) (j : Fin m) : PowerSeries R :=
  PowerSeries.mk fun n ↦ c n * PowerSeries.coeff (s n) ((f j).subst γ)

/-- The curve `f⁻¹(Σ c_n x_{s(n)} tⁿ)` for `f(γ(t)) = Σ x_n tⁿ`. -/
def transformOfLog (f : Fin m → MvPowerSeries (Fin m) R) (c : ℕ → R) (s : ℕ → ℕ)
    (γ : Fin m → PowerSeries R) (i : Fin m) : PowerSeries R :=
  (compInv f i).subst (logTransform f c s γ)

/-- The Frobenius operator through a logarithm is a transform. -/
theorem frobeniusOfLog_eq (π : R) (q : ℕ) :
    frobeniusOfLog f π q γ = transformOfLog f (fun _ ↦ π) (q * ·) γ := frobeniusOfLog_def f π q γ

/-- The `q`-typification through a logarithm is a transform. -/
theorem typificationOfLog_eq (q : ℕ) : typificationOfLog f q γ =
    transformOfLog f (fun n ↦ if q ^ Nat.log q n = n then 1 else 0) id γ := by
  have h : logTransform f (fun n ↦ if q ^ Nat.log q n = n then 1 else 0) id γ = fun j ↦
      PowerSeries.mk fun n ↦ if q ^ Nat.log q n = n then
        PowerSeries.coeff n ((f j).subst γ) else 0 := by
    funext j
    simp only [logTransform, ite_mul, one_mul, zero_mul, id]
  rw [typificationOfLog_def, ← h]
  rfl

/-- `Σ c_n x_{s(n)} tⁿ` has no constant term. -/
theorem constantCoeff_logTransform (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hs : s 0 = 0) (j : Fin m) :
    MvPowerSeries.constantCoeff (logTransform f c s γ j) = 0 := by
  change PowerSeries.constantCoeff _ = 0
  have h : PowerSeries.constantCoeff ((f j).subst γ) = 0 := constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero hγ) hγ (constantCoeff_of_modEqDegree hf j)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, logTransform, PowerSeries.coeff_mk, hs,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, h, mul_zero]

/-- The transform of a curve has no constant term. -/
theorem constantCoeff_transformOfLog (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hs : s 0 = 0) (i : Fin m) :
    PowerSeries.constantCoeff (transformOfLog f c s γ i) = 0 :=
  constantCoeff_compInv_subst hf (constantCoeff_logTransform hf hγ hs) i

/-- The transform of a curve is determined by its image under the logarithm. -/
theorem eq_transformOfLog (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hs : s 0 = 0) {δ : Fin m → PowerSeries R}
    (hδ0 : ∀ j, PowerSeries.constantCoeff (δ j) = 0)
    (hδ : ∀ j, (f j).subst δ = logTransform f c s γ j) : δ = transformOfLog f c s γ :=
  eq_of_subst_eq hf hδ0 (constantCoeff_transformOfLog hf hγ hs) fun j ↦ (hδ j).trans
    (subst_compInv_subst hf (constantCoeff_logTransform hf hγ hs) j).symm

/-- Base change of the transform of a curve. -/
theorem map_transformOfLog (ρ : R →+* S) (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (hs : s 0 = 0) (i : Fin m) :
    PowerSeries.map ρ (transformOfLog f c s γ i) =
      transformOfLog (fun j ↦ MvPowerSeries.map ρ (f j)) (fun n ↦ ρ (c n)) s
        (fun j ↦ PowerSeries.map ρ (γ j)) i := by
  refine (map_compInv_subst ρ hf (constantCoeff_logTransform hf hγ hs) i).trans ?_
  rw [transformOfLog]
  congr 1
  funext j
  refine PowerSeries.ext fun n ↦ ?_
  change PowerSeries.coeff n (PowerSeries.map ρ _) = _
  have h : PowerSeries.map ρ ((f j).subst γ) =
      (MvPowerSeries.map ρ (f j)).subst fun j ↦ PowerSeries.map ρ (γ j) :=
    map_subst (hasSubst_of_constantCoeff_zero hγ) (f j)
  rw [PowerSeries.coeff_map, logTransform, logTransform, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    map_mul, ← h, PowerSeries.coeff_map]

end Transform

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] {K : Type*} [Field K] [Algebra A K] [FaithfulSMul A K] {R : Type*}
  [CommRing R] [Algebra A R] {m q : ℕ} {π : A} {M : MvFormalAModule A R m} {γ : M.law.Curve}

/-- An operator on curves defined by its value on the universal curve is given by any classifying
map. -/
theorem toFun_epsilon (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q) (hq : 2 ≤ q)
    {φ : MvPolynomial (SCIdx m) A →ₐ[A] R} (hφ : M.IsClassifying K π hq φ γ)
    {T : Fin m → PowerSeries (MvPolynomial (SCIdx m) K)}
    (hT : ∀ i, PowerSeries.constantCoeff (T i) = 0)
    {w : Fin m → PowerSeries (MvPolynomial (SCIdx m) A)}
    (hw : ∀ i, PowerSeries.map (MvPolynomial.map (algebraMap A K)) (w i) = T i) (i : Fin m) :
    (@Classical.epsilon M.law.Curve ⟨0⟩ fun δ ↦ ∃ φ, M.IsClassifying K π hq φ γ ∧
      ∀ i, IsPushforward φ (T i) (δ.toFun i)).toFun i =
        PowerSeries.map (φ : MvPolynomial (SCIdx m) A →+* R) (w i) := by
  have hinj := MvPolynomial.map_injective (σ := SCIdx m) _ (FaithfulSMul.algebraMap_injective A K)
  have hw0 (i : Fin m) : PowerSeries.coeff 0 (w i) = 0 := hinj <| by
    rw [← PowerSeries.coeff_map, hw, PowerSeries.coeff_zero_eq_constantCoeff_apply, hT, map_zero]
  have hex : ∃ δ : M.law.Curve, ∃ φ, M.IsClassifying K π hq φ γ ∧
      ∀ i, IsPushforward φ (T i) (δ.toFun i) :=
    ⟨⟨fun i ↦ PowerSeries.map (φ : MvPolynomial (SCIdx m) A →+* R) (w i), fun i ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hw0, map_zero]⟩,
      φ, hφ, fun i ↦ ⟨w i, hw i, rfl⟩⟩
  obtain ⟨φ', hφ', h'⟩ := Classical.epsilon_spec hex
  obtain ⟨w', hw', h⟩ := h' i
  have hww : w' = w i := MvPowerSeries.ext fun e ↦ hinj <| by
    rw [← coeff_map, hw']
    exact congrArg (MvPowerSeries.coeff e) (hw i).symm
  rw [isClassifying_unique K hπ hcard hq hφ hφ', ← hww]
  exact h.symm

section Presentation

variable {B L : Type*} [CommRing B] [Algebra A B] [CommRing L] [Algebra A L] [Algebra B L]
  [Algebra K L] [IsScalarTower A B L] [IsScalarTower A K L]
  {G : InfiniteDimFormalAModule A B (Fin m)} {g : Fin m → MvPowerSeries (Fin m) L}

omit [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] [FaithfulSMul A K]
  [Algebra A R] [Algebra A B] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L] in
/-- The specialisation of the indeterminates `S` among `S`, `C`. -/
theorem specialise_rename (v : SCIdx m → B) (x : MvPolynomial (SIdx m) K) :
    specialise K (algebraMap B L) v (MvPolynomial.rename Sum.inl x) =
      specialise K (algebraMap B L) (fun s ↦ v (.inl s)) x := by
  refine DFunLike.congr_fun (f := (specialise K (algebraMap B L) v).comp
    (MvPolynomial.rename Sum.inl).toRingHom) (g := specialise K (algebraMap B L) fun s ↦ v (.inl s))
    (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun s ↦ ?_) x
  · rw [RingHom.comp_apply, specialise_C]
    exact (congrArg _ (MvPolynomial.rename_C _ _)).trans (specialise_C _ _ _)
  · rw [RingHom.comp_apply, specialise_X]
    exact (congrArg _ (MvPolynomial.rename_X _ _)).trans (specialise_X _ _ _)

omit [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] [FaithfulSMul A K] in
/-- A series over `K[S]` with coefficients in `A[S]` and its specialisations. -/
theorem isPushforward_of_specialise (hinj : Function.Injective (algebraMap B L)) (φ : B →ₐ[A] R)
    {v : SCIdx m → B} {σ : Type*} {w : MvPowerSeries σ (MvPolynomial (SIdx m) A)}
    {u : MvPowerSeries σ (MvPolynomial (SIdx m) K)}
    (hw : MvPowerSeries.map (MvPolynomial.map (algebraMap A K)) w = u) {y : MvPowerSeries σ B}
    (hy : MvPowerSeries.map (specialise K (algebraMap B L) fun s ↦ v (.inl s)) u =
      MvPowerSeries.map (algebraMap B L) y) :
    IsPushforward (φ.comp (MvPolynomial.aeval v))
      (MvPowerSeries.map (MvPolynomial.rename Sum.inl).toRingHom u)
      (MvPowerSeries.map (φ : B →+* R) y) := by
  refine ⟨MvPowerSeries.map (MvPolynomial.rename Sum.inl).toRingHom w, ?_, ?_⟩
  · rw [← hw]
    refine MvPowerSeries.ext fun e ↦ ?_
    rw [coeff_map, coeff_map, coeff_map, coeff_map]
    exact MvPolynomial.map_rename _ _ _
  · refine MvPowerSeries.ext fun e ↦ ?_
    have h := congrArg (coeff e) hy
    rw [← hw, coeff_map, coeff_map, coeff_map] at h
    rw [coeff_map, coeff_map, coeff_map]
    refine congrArg φ (hinj ((specialise_map (K := K) v
      (MvPolynomial.rename Sum.inl (coeff e w))).symm.trans ?_))
    rw [MvPolynomial.map_rename, specialise_rename, h]

/-- A formal `A`-module that is the image under `φ` of one with a logarithm has a classifying map
for every curve that lifts along `φ`. -/
theorem exists_isClassifying (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q)
    (hq : 2 ≤ q) (hinj : Function.Injective (algebraMap B L)) (hg : G.IsLogarithm g) (φ : B →ₐ[A] R)
    (hlaw : ∀ i, MvPowerSeries.map (φ : B →+* R) (G.law i) = M.law.toFun i)
    (hsmul : ∀ a i, MvPowerSeries.map (φ : B →+* R) (G.smul a i) = M.smul a i)
    {γ' : Fin m → PowerSeries B} (h0 : ∀ i, PowerSeries.constantCoeff (γ' i) = 0)
    (hγ : ∀ i, PowerSeries.map (φ : B →+* R) (γ' i) = γ.toFun i) :
    ∃ v : SCIdx m → B, M.IsClassifying K π hq (φ.comp (MvPolynomial.aeval v)) γ ∧
      (∀ i, MvPowerSeries.map (specialise K (algebraMap B L) v) (logSC K π hq m i) = g i) ∧
      ∀ i, PowerSeries.map (specialise K (algebraMap B L) v) (universalCurve K m i) =
        PowerSeries.map (algebraMap B L) (γ' i) := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_specialise_eq (K := K) hπ hcard hq hg
  have hf := modEqDegree_two_logSSharp K π hq m
  refine ⟨Sum.elim (fun s ↦ ψ (MvPolynomial.X s)) fun k ↦ PowerSeries.coeff (k.1 : ℕ) (γ' k.2),
    ⟨fun i ↦ ?_, fun a i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨w, hw⟩ := exists_map_eq_lawS K hπ hcard hq m i
    rw [← hlaw]
    refine isPushforward_of_specialise hinj φ hw ?_
    rw [← (lawOfLog_of_isLogarithm hg).1, ← funext hψ]
    exact map_lawOfLog _ hf i
  · obtain ⟨w, hw⟩ := exists_map_eq_smulS K hπ hcard hq m a i
    rw [← hsmul]
    refine isPushforward_of_specialise hinj φ hw ?_
    have ha : specialise K (algebraMap B L) (fun s ↦ ψ (MvPolynomial.X s)) (algebraMap A _ a) =
        algebraMap A L a := by
      rw [IsScalarTower.algebraMap_apply A K L]
      exact specialise_C _ _ _
    rw [← (lawOfLog_of_isLogarithm hg).2, ← ha, ← funext hψ]
    exact map_smulOfLog _ hf _ i
  · refine PowerSeries.ext fun n ↦ ?_
    rw [← hγ, PowerSeries.coeff_map, PowerSeries.coeff_map, universalCurve, PowerSeries.coeff_mk]
    refine congrArg φ ?_
    split_ifs with hn
    · exact MvPolynomial.aeval_X _ _
    · rw [Nat.eq_zero_of_not_pos hn, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
  · refine MvPowerSeries.ext fun e ↦ ?_
    rw [← hψ, coeff_map, coeff_map, coeff_map]
    exact specialise_rename _ _
  · refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, universalCurve, PowerSeries.coeff_mk]
    split_ifs with hn
    · exact specialise_X _ _ _
    · rw [Nat.eq_zero_of_not_pos hn, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero,
        map_zero]

/-- The transform of the universal curve has no constant term. -/
theorem constantCoeff_universalCurve (R : Type*) [CommRing R] (m : ℕ) (i : Fin m) :
    PowerSeries.constantCoeff (universalCurve R m i) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, universalCurve, PowerSeries.coeff_mk,
    dif_neg (lt_irrefl 0)]

/-- An operator on curves that is given on the universal curve by a transform of the logarithm is
given by the same transform of the logarithm `g`, on the curves that lift to `B`. -/
theorem toFun_epsilon_of_isLogarithm (hπ : Irreducible π)
    (hcard : Nat.card (ResidueField A) = q) (hq : 2 ≤ q)
    (hinj : Function.Injective (algebraMap B L)) (hg : G.IsLogarithm g) (φ : B →ₐ[A] R)
    (hlaw : ∀ i, MvPowerSeries.map (φ : B →+* R) (G.law i) = M.law.toFun i)
    (hsmul : ∀ a i, MvPowerSeries.map (φ : B →+* R) (G.smul a i) = M.smul a i)
    {γ' δ' : Fin m → PowerSeries B} (h0 : ∀ i, PowerSeries.constantCoeff (γ' i) = 0)
    (hγ : ∀ i, PowerSeries.map (φ : B →+* R) (γ' i) = γ.toFun i)
    (hδ0 : ∀ i, PowerSeries.constantCoeff (δ' i) = 0) {c : ℕ → A} {s : ℕ → ℕ} (hs : s 0 = 0)
    (hδ : ∀ i, (g i).subst (fun j ↦ PowerSeries.map (algebraMap B L) (δ' j)) =
      logTransform g (fun n ↦ algebraMap A L (c n)) s
        (fun j ↦ PowerSeries.map (algebraMap B L) (γ' j)) i)
    (hT : ∀ i, ∃ w : PowerSeries (MvPolynomial (SCIdx m) A),
      PowerSeries.map (MvPolynomial.map (algebraMap A K)) w = transformOfLog (logSC K π hq m)
        (fun n ↦ algebraMap A _ (c n)) s (universalCurve K m) i) (i : Fin m) :
    (@Classical.epsilon M.law.Curve ⟨0⟩ fun δ ↦ ∃ φ, M.IsClassifying K π hq φ γ ∧
      ∀ i, IsPushforward φ (transformOfLog (logSC K π hq m) (fun n ↦ algebraMap A _ (c n)) s
        (universalCurve K m) i) (δ.toFun i)).toFun i = PowerSeries.map (φ : B →+* R) (δ' i) := by
  choose w hw using hT
  obtain ⟨v, hv, hvg, hvγ⟩ := exists_isClassifying (K := K) hπ hcard hq hinj hg φ hlaw hsmul h0 hγ
  have hf := modEqDegree_two_logSC K π hq m
  rw [toFun_epsilon hπ hcard hq hv (constantCoeff_transformOfLog hf
    (constantCoeff_universalCurve _ m) hs) hw i]
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  refine congrArg φ (hinj ((specialise_map (K := K) v (PowerSeries.coeff n (w i))).symm.trans ?_))
  have hmap {y : Fin m → PowerSeries B} (hy : ∀ i, PowerSeries.constantCoeff (y i) = 0)
      (i : Fin m) : PowerSeries.constantCoeff (PowerSeries.map (algebraMap B L) (y i)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hy, map_zero]
  have ha (a : A) : specialise K (algebraMap B L) v (algebraMap A _ a) = algebraMap A L a := by
    rw [IsScalarTower.algebraMap_apply A K L]
    exact specialise_C _ _ _
  have h1 := map_transformOfLog (specialise K (algebraMap B L) v) hf
    (c := fun n ↦ algebraMap A _ (c n)) (constantCoeff_universalCurve _ m) hs i
  simp only [hvg, hvγ, ha] at h1
  have h2 := congrFun (eq_transformOfLog (fun i n hn ↦ hg.2.1 i n hn) (hmap h0) hs (hmap hδ0) hδ) i
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, hw, h1, ← PowerSeries.coeff_map, h2]

/-- The Frobenius operator `f_π` on a curve `φ_* γ'` is `φ_* δ'`, for `g(δ') = Σ π x_{qn} tⁿ`, where
`g(γ') = Σ x_n tⁿ`. -/
theorem toFun_frobenius (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q) (hq : 2 ≤ q)
    (hinj : Function.Injective (algebraMap B L)) (hg : G.IsLogarithm g) (φ : B →ₐ[A] R)
    (hlaw : ∀ i, MvPowerSeries.map (φ : B →+* R) (G.law i) = M.law.toFun i)
    (hsmul : ∀ a i, MvPowerSeries.map (φ : B →+* R) (G.smul a i) = M.smul a i)
    {γ' δ' : Fin m → PowerSeries B} (h0 : ∀ i, PowerSeries.constantCoeff (γ' i) = 0)
    (hγ : ∀ i, PowerSeries.map (φ : B →+* R) (γ' i) = γ.toFun i)
    (hδ0 : ∀ i, PowerSeries.constantCoeff (δ' i) = 0)
    (hδ : ∀ i, (g i).subst (fun j ↦ PowerSeries.map (algebraMap B L) (δ' j)) =
      PowerSeries.mk fun n ↦ algebraMap A L π * PowerSeries.coeff (q * n)
        ((g i).subst fun j ↦ PowerSeries.map (algebraMap B L) (γ' j))) (i : Fin m) :
    (M.frobenius K π hq γ).toFun i = PowerSeries.map (φ : B →+* R) (δ' i) := by
  have h := toFun_epsilon_of_isLogarithm (K := K) (M := M) (γ := γ) hπ hcard hq hinj hg φ hlaw hsmul
    h0 hγ hδ0 (c := fun _ ↦ π) (s := (q * ·)) (mul_zero q) hδ (fun i ↦ by
      rw [← frobeniusOfLog_eq]
      exact exists_map_eq_frobeniusOfLog K hπ hcard hq m i) i
  simp only [← frobeniusOfLog_eq] at h
  exact h

/-- The `q`-typification of a curve `φ_* γ'` is `φ_* δ'`, for `g(δ') = Σ x_{qⁱ} t^{qⁱ}`, where
`g(γ') = Σ x_n tⁿ`. -/
theorem toFun_qTypification (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q)
    (hq : 2 ≤ q) (hinj : Function.Injective (algebraMap B L)) (hg : G.IsLogarithm g)
    (φ : B →ₐ[A] R) (hlaw : ∀ i, MvPowerSeries.map (φ : B →+* R) (G.law i) = M.law.toFun i)
    (hsmul : ∀ a i, MvPowerSeries.map (φ : B →+* R) (G.smul a i) = M.smul a i)
    {γ' δ' : Fin m → PowerSeries B} (h0 : ∀ i, PowerSeries.constantCoeff (γ' i) = 0)
    (hγ : ∀ i, PowerSeries.map (φ : B →+* R) (γ' i) = γ.toFun i)
    (hδ0 : ∀ i, PowerSeries.constantCoeff (δ' i) = 0)
    (hδ : ∀ i, (g i).subst (fun j ↦ PowerSeries.map (algebraMap B L) (δ' j)) =
      PowerSeries.mk fun n ↦ algebraMap A L (if q ^ Nat.log q n = n then 1 else 0) *
        PowerSeries.coeff n ((g i).subst fun j ↦ PowerSeries.map (algebraMap B L) (γ' j)))
    (i : Fin m) : (M.qTypification K π hq γ).toFun i = PowerSeries.map (φ : B →+* R) (δ' i) := by
  have hc : (fun n ↦ algebraMap A (MvPolynomial (SCIdx m) K)
      (if q ^ Nat.log q n = n then 1 else 0)) = fun n ↦
        if q ^ Nat.log q n = n then 1 else 0 := funext fun n ↦ by
    rw [apply_ite (algebraMap A _), map_one, map_zero]
  have h := toFun_epsilon_of_isLogarithm (K := K) (M := M) (γ := γ) hπ hcard hq hinj hg φ hlaw hsmul
    h0 hγ hδ0 (c := fun n ↦ if q ^ Nat.log q n = n then 1 else 0) (s := id) rfl hδ (fun i ↦ by
      rw [hc, ← typificationOfLog_eq]
      exact exists_map_eq_typificationOfLog K hπ hcard hq m i) i
  simp only [hc, ← typificationOfLog_eq] at h
  exact h

end Presentation

end ComplementaryLemmas.FunctionalEquation
