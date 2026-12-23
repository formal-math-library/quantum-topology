import Canon.Lemmas.ClassicalLanglands.Mukai.PointSupport
import Canon.Lemmas.ClassicalLanglands.Mukai.RegularPoint
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Complexes with acyclic fibres away from a regular point

A complex of finite projective modules in degrees `0, …, g` over a Jacobson ring is exact if its
reductions modulo all maximal ideals are exact. If they are exact away from a maximal ideal `m`
whose local ring is regular of dimension `g` and the fibre at `m` has, scheme-theoretically, a
single class in degree zero, the complex is exact below degree `g` and its cohomology in degree
`g` is the residue field at `m`. For the derived push-forward of the Poincaré bundle this is the
identification with the skyscraper at the origin in degree `g`.

## Main results

* `CochainFamily.exact_of_exact_mod`
* `CochainFamily.ringKrullDim_le_of_isolatedPoint`
* `CochainFamily.exact_and_top_of_isolatedPoint`
-/

universe u v

namespace LocalizedModule

variable {R : Type u} [CommRing R] {S : Submonoid R} {M N : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)

lemma map_apply_mk (x : M) (s : S) : map S f (mk x s) = mk (f x) s :=
  IsLocalizedModule.map_LocalizedModules S f x s

lemma mk_eq_zero_iff (x : M) (s : S) : mk x s = 0 ↔ ∃ u ∈ S, u • x = 0 := by
  rw [← zero_mk (1 : S), mk_eq]
  simp only [one_smul, smul_zero, Submonoid.smul_def]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, u.2, hu⟩, fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hu⟩, h⟩⟩

/-- A fraction lies in the range of a localised map if a multiple of its numerator lies in the
range. -/
lemma mk_mem_range_map_iff (y : N) (s : S) :
    mk y s ∈ LinearMap.range (map S f) ↔ ∃ u ∈ S, u • y ∈ LinearMap.range f := by
  constructor
  · rintro ⟨z, hz⟩
    induction z using induction_on with
    | _ e t =>
      rw [map_apply_mk, mk_eq] at hz
      obtain ⟨c, hc⟩ := hz
      refine ⟨c * t, (c * t).2, ((c * s : S) : R) • e, ?_⟩
      rw [map_smul]
      simpa only [Submonoid.coe_mul, mul_smul, Submonoid.smul_def] using hc
  · rintro ⟨u, hu, e, he⟩
    refine ⟨mk e (⟨u, hu⟩ * s), ?_⟩
    rw [map_apply_mk, he]
    exact mk_cancel_common_left ⟨u, hu⟩ s y

/-- A fraction in `J • ⊤` has a multiple of its numerator in `(comap J) • ⊤`. -/
lemma exists_smul_mem_of_mk_mem_smul_top {J : Ideal (Localization S)} {y : M} {s : S}
    (h : mk y s ∈ J • (⊤ : Submodule (Localization S) (LocalizedModule S M))) :
    ∃ u ∈ S, u • y ∈ J.comap (algebraMap R (Localization S)) • (⊤ : Submodule R M) := by
  suffices ∃ x t, mk x t = mk y s ∧
      x ∈ J.comap (algebraMap R (Localization S)) • (⊤ : Submodule R M) by
    obtain ⟨x, t, hxy, hx⟩ := this
    obtain ⟨c, hc⟩ := mk_eq.1 hxy
    refine ⟨(c * t : S), (c * t).2, ?_⟩
    rw [Submonoid.coe_mul, mul_smul]
    simp only [Submonoid.smul_def] at hc
    rw [← hc]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hx)
  refine Submodule.smul_induction_on h (fun a ha z _ ↦ ?_) fun z z' hz hz' ↦ ?_
  · induction z using induction_on with
    | _ x t =>
      obtain ⟨⟨a, w⟩, rfl⟩ := IsLocalization.mk'_surjective S a
      refine ⟨a • x, w * t, ?_, Submodule.smul_mem_smul ?_ trivial⟩
      · rw [← Localization.mk_eq_mk', mk_smul_mk]
      · exact Ideal.mem_comap.2 ((IsLocalization.mk'_mem_iff).1 ha)
  · obtain ⟨x, t, rfl, hx⟩ := hz
    obtain ⟨x', t', rfl, hx'⟩ := hz'
    refine ⟨t' • x + t • x', t * t', mk_add_mk.symm, Submodule.add_mem _ ?_ ?_⟩
    · exact Submodule.smul_mem _ _ hx
    · exact Submodule.smul_mem _ _ hx'

/-- The image of `I • ⊤` lies in `(I R_S) • ⊤`. -/
lemma mk_mem_map_smul_top {I : Ideal R} {x : M} (hx : x ∈ I • (⊤ : Submodule R M)) (s : S) :
    mk x s ∈ I.map (algebraMap R (Localization S)) •
      (⊤ : Submodule (Localization S) (LocalizedModule S M)) := by
  revert s
  refine Submodule.smul_induction_on hx (fun a ha z _ s ↦ ?_) fun z z' hz hz' s ↦ ?_
  · rw [← smul'_mk, ← algebraMap_smul (Localization S) a]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) trivial
  · have := Submodule.add_mem _ (hz s) (hz' s)
    rwa [← mk_cancel_common_left s s (z + z'), smul_add, ← mk_add_mk]

section AtPrime

variable {m : Ideal R} [m.IsMaximal]

/-- A fraction in the maximal ideal times the localised module has numerator in `m • ⊤`. -/
lemma mem_smul_top_of_mk_mem_maximalIdeal {x : M} {s : m.primeCompl}
    (h : mk x s ∈ IsLocalRing.maximalIdeal (Localization.AtPrime m) •
      (⊤ : Submodule (Localization.AtPrime m) _)) : x ∈ m • (⊤ : Submodule R M) := by
  obtain ⟨u, hu, h'⟩ := exists_smul_mem_of_mk_mem_smul_top h
  rw [show Ideal.comap (algebraMap R (Localization.AtPrime m))
    (IsLocalRing.maximalIdeal (Localization.AtPrime m)) = m from
      Localization.AtPrime.under_maximalIdeal] at h'
  obtain ⟨v, w, hw, hvw⟩ := ‹m.IsMaximal›.exists_inv hu
  rw [← one_smul R x, ← hvw, add_smul, mul_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ v h') (Submodule.smul_mem_smul hw trivial)

/-- An element of `m • ⊤` gives fractions in the maximal ideal times the localised module. -/
lemma mk_mem_maximalIdeal_smul_top {x : M} (s : m.primeCompl) (hx : x ∈ m • (⊤ : Submodule R M)) :
    mk x s ∈ IsLocalRing.maximalIdeal (Localization.AtPrime m) •
      (⊤ : Submodule (Localization.AtPrime m) _) :=
  (Localization.AtPrime.map_eq_maximalIdeal (I := m)) ▸ mk_mem_map_smul_top hx s

end AtPrime

end LocalizedModule

namespace CochainFamily

open IsLocalRing

variable {R : Type u} [CommRing R] [IsJacobsonRing R] {C : ℤ → Type v} [∀ i, AddCommGroup (C i)]
  [∀ i, Module R (C i)] [∀ i, Module.Finite R (C i)] [∀ i, Module.Projective R (C i)]
  (d : ∀ i j, C i →ₗ[R] C j) (hd : ∀ i j k, i + 1 = j → j + 1 = k → ∀ x, d j k (d i j x) = 0)
  {g : ℕ} (hneg : ∀ i, i < 0 → Subsingleton (C i)) (hpos : ∀ i, (g : ℤ) < i → Subsingleton (C i))

omit [IsJacobsonRing R] in
include hd hpos in
/-- A bounded complex of finite projective modules exact modulo every maximal ideal is exact. -/
theorem exact_of_exact_mod (hex : ∀ q : Ideal R, q.IsMaximal → ∀ i j k, i + 1 = j → j + 1 = k →
      ∀ z, d j k z ∈ q • (⊤ : Submodule R (C k)) →
        z ∈ LinearMap.range (d i j) ⊔ q • (⊤ : Submodule R (C j)))
    {i j k : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k) {z : C j} (hz : d j k z = 0) :
    z ∈ LinearMap.range (d i j) := by
  let I : Ideal R := (LinearMap.range (d i j)).comap (LinearMap.toSpanSingleton R (C j) z)
  suffices I = ⊤ by simpa [I] using (Ideal.eq_top_iff_one I).1 this
  by_contra hI
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨s, hs, h⟩ := exists_smul_mem_range_of_exact_mod d hd hpos q (hex q hq) hij hjk
  exact hs (hle (h z hz))

variable (m : Ideal R) [m.IsMaximal]
  (hex : ∀ q : Ideal R, q.IsMaximal → q ≠ m → ∀ i j k, i + 1 = j → j + 1 = k →
    ∀ z, d j k z ∈ q • (⊤ : Submodule R (C k)) →
      z ∈ LinearMap.range (d i j) ⊔ q • (⊤ : Submodule R (C j)))

omit [IsJacobsonRing R] [m.IsMaximal] in
include hd hpos hex in
/-- A cocycle that is a coboundary near `m` is a coboundary. -/
theorem mem_range_of_exists_smul_mem {i j k : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k) {z : C j}
    (hz : d j k z = 0) {u : R} (hu : u ∉ m) (huz : u • z ∈ LinearMap.range (d i j)) :
    z ∈ LinearMap.range (d i j) := by
  let I : Ideal R := (LinearMap.range (d i j)).comap (LinearMap.toSpanSingleton R (C j) z)
  suffices I = ⊤ by simpa [I] using (Ideal.eq_top_iff_one I).1 this
  by_contra hI
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal I hI
  by_cases hqm : q = m
  · exact hu (hqm ▸ hle huz)
  obtain ⟨s, hs, h⟩ := exists_smul_mem_range_of_exact_mod d hd hpos q (hex q hq hqm) hij hjk
  exact hs (hle (h z hz))

omit [IsJacobsonRing R] [∀ i, Module.Finite R (C i)] [∀ i, Module.Projective R (C i)]
  [m.IsMaximal] in
include hd in
/-- A localisation of a complex is a complex. -/
theorem localizedMap_localizedMap_apply_eq_zero (S : Submonoid R) {i j k : ℤ} (hij : i + 1 = j)
    (hjk : j + 1 = k) (x : LocalizedModule S (C i)) :
    LocalizedModule.map S (d j k) (LocalizedModule.map S (d i j) x) = 0 := by
  induction x using LocalizedModule.induction_on with
  | _ x s => simp only [LocalizedModule.map_apply_mk, hd i j k hij hjk, LocalizedModule.zero_mk]

include hd hpos hex in
/-- Powers of the maximal ideal of the local ring at `m` kill the cohomology there. -/
theorem exists_pow_smul_mem_range_localizedMap (r : Localization.AtPrime m)
    (hr : r ∈ maximalIdeal (Localization.AtPrime m)) (i j k : ℤ) (hij : i + 1 = j)
    (hjk : j + 1 = k) (z : LocalizedModule m.primeCompl (C j))
    (hz : LocalizedModule.map m.primeCompl (d j k) z = 0) :
    ∃ n : ℕ, r ^ n • z ∈ LinearMap.range (LocalizedModule.map m.primeCompl (d i j)) := by
  induction z using LocalizedModule.induction_on with
  | _ x s =>
    simp only [LocalizedModule.map_apply_mk, LocalizedModule.mk_eq_zero_iff] at hz
    obtain ⟨u, hu, hux⟩ := hz
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl r
    have ha : a ∈ m := (IsLocalization.AtPrime.mk'_mem_maximal_iff _ m a t).1 hr
    obtain ⟨n, e, he⟩ := exists_pow_smul_mem_range_of_exact_mod d hd hpos m hex ha hij hjk
      (z := u • x) (by rw [map_smul, hux])
    refine ⟨n, ?_⟩
    rw [← IsLocalization.mk'_pow, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk,
      LocalizedModule.mk_mem_range_map_iff]
    exact ⟨u, hu, e, by rw [he, smul_comm]⟩

omit [IsJacobsonRing R] [∀ i, Module.Finite R (C i)] [∀ i, Module.Projective R (C i)]
  [m.IsMaximal] in
lemma subsingleton_localizedModule (S : Submonoid R) (i : ℤ) [Subsingleton (C i)] :
    Subsingleton (LocalizedModule S (C i)) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    induction x using LocalizedModule.induction_on with
    | _ x s => rw [Subsingleton.elim x 0, LocalizedModule.zero_mk]

variable [IsRegularLocalRing (Localization.AtPrime m)]
  {x₀ : C 0} (hx₀ : x₀ ∉ m • (⊤ : Submodule R (C 0)))
  (hdx₀ : d 0 1 x₀ ∈ m • (⊤ : Submodule R (C 1)))
  (hline : ∀ x : C 0, d 0 1 x ∈ m • (⊤ : Submodule R (C 1)) →
    ∃ a : R, x - a • x₀ ∈ m • (⊤ : Submodule R (C 0)))
  (huniv : ∀ (J : Ideal R) (x : C 0), x ∉ m • (⊤ : Submodule R (C 0)) →
    d 0 1 x ∈ J • (⊤ : Submodule R (C 1)) → ∀ r ∈ m, ∃ s ∉ m, s * r ∈ J)

include hd hneg hpos hex hx₀ hdx₀ in
/-- A class of degree zero in the fibre at `m` bounds the dimension at `m` by the amplitude. -/
theorem ringKrullDim_le_of_isolatedPoint : ringKrullDim (Localization.AtPrime m) ≤ g :=
  ringKrullDim_le_amplitude (R := Localization.AtPrime m)
    (fun i j ↦ LocalizedModule.map m.primeCompl (d i j))
    (fun _ _ _ ↦ localizedMap_localizedMap_apply_eq_zero d hd _)
    (fun i hi ↦ have := hneg i hi; subsingleton_localizedModule _ i)
    (fun i hi ↦ have := hpos i hi; subsingleton_localizedModule _ i)
    (exists_pow_smul_mem_range_localizedMap d hd hpos m hex)
    (x₀ := LocalizedModule.mk x₀ 1)
    (fun h ↦ hx₀ (LocalizedModule.mem_smul_top_of_mk_mem_maximalIdeal h))
    (by simpa only [LocalizedModule.map_apply_mk]
      using LocalizedModule.mk_mem_maximalIdeal_smul_top 1 hdx₀)

include hd hneg hpos hex hx₀ hdx₀ hline huniv in
/-- In dimension `g` the complex is exact below degree `g` and its cohomology in degree `g` is
the residue field at `m`. -/
theorem exact_and_top_of_isolatedPoint (hdim : ringKrullDim (Localization.AtPrime m) = g) :
    (∀ i j k, i + 1 = j → j + 1 = k → j < (g : ℤ) → ∀ z, d j k z = 0 →
      z ∈ LinearMap.range (d i j)) ∧
    ∀ i j, i + 1 = j → j = (g : ℤ) →
      Nonempty ((C j ⧸ LinearMap.range (d i j)) ≃ₗ[R] R ⧸ m) := by
  let S := m.primeCompl
  let d' : ∀ i j, LocalizedModule S (C i) →ₗ[Localization S] LocalizedModule S (C j) :=
    fun i j ↦ LocalizedModule.map S (d i j)
  have hmax : m.map (algebraMap R (Localization S)) = maximalIdeal (Localization.AtPrime m) :=
    Localization.AtPrime.map_eq_maximalIdeal
  have hne := exact_and_top_of_ringKrullDim_eq (R := Localization.AtPrime m) d'
    (fun _ _ _ ↦ localizedMap_localizedMap_apply_eq_zero d hd _) (g := g)
    (fun i hi ↦ have := hneg i hi; subsingleton_localizedModule _ i)
    (fun i hi ↦ have := hpos i hi; subsingleton_localizedModule _ i)
    (exists_pow_smul_mem_range_localizedMap d hd hpos m hex)
    (x₀ := LocalizedModule.mk x₀ 1)
    (fun h ↦ hx₀ (LocalizedModule.mem_smul_top_of_mk_mem_maximalIdeal h))
    (by simpa only [d', LocalizedModule.map_apply_mk]
      using LocalizedModule.mk_mem_maximalIdeal_smul_top 1 hdx₀)
    (fun x hx ↦ by
      induction x using LocalizedModule.induction_on with
      | _ x s =>
        simp only [d', LocalizedModule.map_apply_mk] at hx
        obtain ⟨a, ha⟩ := hline x (LocalizedModule.mem_smul_top_of_mk_mem_maximalIdeal hx)
        refine ⟨Localization.mk a s, ?_⟩
        rw [LocalizedModule.mk_smul_mk, mul_one]
        have := LocalizedModule.mk_mem_maximalIdeal_smul_top s ha
        simpa only [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_sub] using this)
    (fun J x hx hdx ↦ by
      induction x using LocalizedModule.induction_on with
      | _ x s =>
        simp only [d', LocalizedModule.map_apply_mk] at hdx
        obtain ⟨u, hu, hux⟩ := LocalizedModule.exists_smul_mem_of_mk_mem_smul_top hdx
        have hJ := huniv (J.comap (algebraMap R _)) (u • x) (fun h ↦ hx (by
          obtain ⟨v, w, hw, hvw⟩ := ‹m.IsMaximal›.exists_inv hu
          refine LocalizedModule.mk_mem_maximalIdeal_smul_top s ?_
          rw [← one_smul R x, ← hvw, add_smul, mul_smul]
          exact Submodule.add_mem _ (Submodule.smul_mem _ v h)
            (Submodule.smul_mem_smul hw trivial))) (by rw [map_smul]; exact hux)
        rw [← hmax, Ideal.map_le_iff_le_comap]
        intro r hr
        obtain ⟨t, ht, htJ⟩ := hJ r hr
        exact (J.unit_mul_mem_iff_mem (IsLocalization.map_units (Localization S)
          (⟨t, ht⟩ : S))).1 (by rw [← map_mul]; exact htJ))
    hdim
  refine ⟨fun i j k hij hjk hj z hz ↦ ?_, fun i j hij hj ↦ ?_⟩
  · have h := hne.1 i j k hij hjk hj (LocalizedModule.mk z 1)
      (by simp only [d', LocalizedModule.map_apply_mk, hz, LocalizedModule.zero_mk])
    obtain ⟨u, hu, huz⟩ := (LocalizedModule.mk_mem_range_map_iff (d i j) z 1).1 h
    exact mem_range_of_exists_smul_mem d hd hpos m hex hij hjk hz hu huz
  · obtain ⟨e⟩ := hne.2 i j hij hj
    let ψ : C j →ₗ[R] m.ResidueField :=
      (e.toLinearMap ∘ₗ (LinearMap.range (d' i j)).mkQ).restrictScalars R ∘ₗ
        LocalizedModule.mkLinearMap S (C j)
    have := hpos (j + 1) (by omega)
    have hker : LinearMap.ker ψ = LinearMap.range (d i j) := by
      ext z
      simp only [LinearMap.mem_ker, ψ, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
        Function.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff _ e.injective,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LocalizedModule.mkLinearMap_apply, d',
        LocalizedModule.mk_mem_range_map_iff]
      exact ⟨fun ⟨u, hu, huz⟩ ↦ mem_range_of_exists_smul_mem d hd hpos m hex hij rfl
        (Subsingleton.elim _ _) hu huz,
        fun h ↦ ⟨1, one_mem S, by rwa [one_smul]⟩⟩
    have hsurj : Function.Surjective ψ := by
      intro c
      obtain ⟨w, rfl⟩ := e.surjective c
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      induction w using LocalizedModule.induction_on with
      | _ x s =>
        obtain ⟨v, w, hw, hvw⟩ := ‹m.IsMaximal›.exists_inv s.2
        refine ⟨v • x, ?_⟩
        let c := e (Submodule.Quotient.mk (LocalizedModule.mk x s))
        have h1 : ψ x = (s : R) • c := by
          change e (Submodule.Quotient.mk (LocalizedModule.mk x 1)) = _
          rw [← LocalizedModule.mk_cancel s x, Submonoid.smul_def, ← LocalizedModule.smul'_mk,
            ← algebraMap_smul (Localization S) (s : R), Submodule.Quotient.mk_smul, map_smul,
            algebraMap_smul]
        rw [map_smul, h1, smul_smul]
        have hw0 : w • c = 0 := by
          rw [Algebra.smul_def, Ideal.algebraMap_residueField_eq_zero.2 hw, zero_mul]
        conv_rhs => rw [← one_smul R (e _), ← hvw, add_smul, hw0, add_zero]
    exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective ψ hsurj) ≪≫ₗ
      (LinearEquiv.ofBijective (Algebra.linearMap (R ⧸ m) m.ResidueField |>.restrictScalars R)
        m.bijective_algebraMap_quotient_residueField).symm⟩

end CochainFamily
