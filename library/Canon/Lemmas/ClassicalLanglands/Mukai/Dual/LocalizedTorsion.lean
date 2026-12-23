import Canon.Lemmas.ClassicalLanglands.Mukai.PointSupportLocal

/-!
# Torsion cohomology of a reduced complex at a point

Let `J` be an ideal of a Jacobson ring `R` in a maximal ideal `m` and `C` a bounded complex of
finite projective modules whose reductions modulo the other maximal ideals over `J` are exact. In
the local ring at `m` the cohomology of `C` modulo `J` is killed by powers of the maximal ideal.

## Main results

* `LocalizedModule.exists_smul_mem_of_mk_mem_map_smul_top`.
* `CochainFamily.exists_pow_smul_mem_range_sup_localizedMap`.
-/

universe u v

namespace LocalizedModule

variable {R : Type u} [CommRing R] {S : Submonoid R} {M : Type v} [AddCommGroup M] [Module R M]

/-- A fraction in `(I R_S) • ⊤` has a multiple of its numerator in `I • ⊤`. -/
lemma exists_smul_mem_of_mk_mem_map_smul_top {I : Ideal R} {y : M} {s : S}
    (h : mk y s ∈ I.map (algebraMap R (Localization S)) •
      (⊤ : Submodule (Localization S) (LocalizedModule S M))) :
    ∃ u ∈ S, u • y ∈ I • (⊤ : Submodule R M) := by
  let π := map S (I • (⊤ : Submodule R M)).mkQ
  have h0 : π (mk y s) = 0 := by
    refine Submodule.smul_induction_on h (fun a ha z _ ↦ ?_) fun z z' hz hz' ↦ by
      rw [map_add, hz, hz', add_zero]
    rw [map_smul]
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨r, hr, rfl⟩ := ha
      rw [algebraMap_smul]
      induction z using induction_on with
      | _ x t =>
        rw [map_apply_mk, smul'_mk, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
          (Submodule.Quotient.mk_eq_zero _).2
            (Submodule.smul_mem_smul hr (Submodule.mem_top : x ∈ (⊤ : Submodule R M))), zero_mk]
    | zero => rw [zero_smul]
    | add a b _ _ ha hb => rw [add_smul, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_eq_mul, mul_smul, ha, smul_zero]
  rw [map_apply_mk, mk_eq_zero_iff] at h0
  obtain ⟨u, hu, huy⟩ := h0
  exact ⟨u, hu, (Submodule.Quotient.mk_eq_zero _).1 (by rw [Submodule.Quotient.mk_smul]; exact huy)⟩

end LocalizedModule

namespace CochainFamily

open IsLocalRing

variable {R : Type u} [CommRing R] [IsJacobsonRing R] {C : ℤ → Type v} [∀ i, AddCommGroup (C i)]
  [∀ i, Module R (C i)] [∀ i, Module.Finite R (C i)] [∀ i, Module.Projective R (C i)]
  (d : ∀ i j, C i →ₗ[R] C j) (hd : ∀ i j k, i + 1 = j → j + 1 = k → ∀ x, d j k (d i j x) = 0)
  {t : ℤ} (ht : ∀ i, t < i → Subsingleton (C i))
  (J : Ideal R) {m : Ideal R} [m.IsMaximal] (hJm : J ≤ m)
  (hex : ∀ q : Ideal R, q.IsMaximal → J ≤ q → q ≠ m → ∀ i j k, i + 1 = j → j + 1 = k →
    ∀ z, d j k z ∈ q • (⊤ : Submodule R (C k)) →
      z ∈ LinearMap.range (d i j) ⊔ q • (⊤ : Submodule R (C j)))

include hd ht hJm hex in
set_option maxHeartbeats 1000000 in
-- quotients of the terms are slow to unify
/-- Powers of the elements of `m` carry cocycles modulo `J` to coboundaries modulo `J`. -/
theorem exists_pow_smul_mem_range_sup {r : R} (hr : r ∈ m) {i j k : ℤ} (hij : i + 1 = j)
    (hjk : j + 1 = k) {z : C j} (hz : d j k z ∈ J • (⊤ : Submodule R (C k))) :
    ∃ n : ℕ, r ^ n • z ∈ LinearMap.range (d i j) ⊔ J • (⊤ : Submodule R (C j)) := by
  let R₀ := R ⧸ J
  let N : ℤ → Type v := fun i => C i ⧸ J • (⊤ : Submodule R (C i))
  have hsurj : Function.Surjective (algebraMap R R₀) := Ideal.Quotient.mk_surjective
  have hfin : ∀ i, Module.Finite R₀ (N i) := fun i => Module.Finite.of_restrictScalars_finite R _ _
  have hproj : ∀ i, Module.Projective R₀ (N i) := fun i => Module.Projective.of_equiv
    ((TensorProduct.quotTensorEquivQuotSMul (C i) J).extendScalarsOfSurjective hsurj)
  let e : ∀ i j, N i →ₗ[R₀] N j := fun i j => LinearMap.extendScalarsOfSurjective hsurj
    ((J • (⊤ : Submodule R (C i))).mapQ (J • ⊤) (d i j) (Submodule.smul_top_le_comap_smul_top _ _))
  have he : ∀ i j x, e i j (Submodule.Quotient.mk x) = Submodule.Quotient.mk (d i j x) :=
    fun i j x => rfl
  let m₀ : Ideal R₀ := m.map (Ideal.Quotient.mk J)
  have hm₀ : m₀.comap (Ideal.Quotient.mk J) = m := Ideal.comap_map_mk hJm
  have : m₀.IsMaximal := ((Ideal.map_eq_top_or_isMaximal_of_surjective _
    Ideal.Quotient.mk_surjective ‹m.IsMaximal›).resolve_left fun h =>
      ‹m.IsMaximal›.ne_top (by rw [← hm₀]; exact (Ideal.comap_eq_top_iff).2 h))
  obtain ⟨n, w, hw⟩ := exists_pow_smul_mem_range_of_exact_mod e (fun i j k h₁ h₂ x => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [he, he, hd i j k h₁ h₂ x, Submodule.Quotient.mk_zero])
    (fun i hi => by
      have := ht i hi
      exact (Submodule.Quotient.mk_surjective _).subsingleton) m₀
    (fun q hq hne i j k h₁ h₂ z hz => by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      let q' := q.comap (Ideal.Quotient.mk J)
      have : q'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      have hJq : J ≤ q' := fun a ha => by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
        exact q.zero_mem
      have hpre : ∀ l (y : C l), (Submodule.Quotient.mk y : N l) ∈ q • (⊤ : Submodule R₀ (N l)) ↔
          y ∈ q' • (⊤ : Submodule R (C l)) := by
        intro l y
        have hq' : q'.map (algebraMap R R₀) = q :=
          Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q
        rw [← hq', ← Submodule.restrictScalars_mem R, Ideal.smul_restrictScalars,
          Submodule.restrictScalars_top, ← Submodule.range_mkQ (J • (⊤ : Submodule R (C l))),
          ← Submodule.map_top, ← Submodule.map_smul'']
        refine ⟨fun ⟨y', hy', e'⟩ => ?_, fun hy => ⟨y, hy, rfl⟩⟩
        have h' := (Submodule.Quotient.eq _).1 e'
        simpa using sub_mem hy' (Submodule.smul_mono_left hJq h')
      rw [he, hpre] at hz
      obtain ⟨_, ⟨w, rfl⟩, v, hv, hwv⟩ :=
        Submodule.mem_sup.1 (hex q' this hJq (fun h => hne (by
          rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q]
          exact congrArg (Ideal.map (Ideal.Quotient.mk J)) h)) i j k h₁ h₂ z hz)
      refine Submodule.mem_sup.2 ⟨_, ⟨Submodule.Quotient.mk w, rfl⟩, Submodule.Quotient.mk v,
        (hpre j v).2 hv, ?_⟩
      rw [he, ← Submodule.Quotient.mk_add, hwv])
    (r := algebraMap R R₀ r) (Ideal.mem_map_of_mem _ hr) hij hjk
    (z := Submodule.Quotient.mk z) (by
      rw [he, Submodule.Quotient.mk_eq_zero]
      exact hz)
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [he, ← map_pow, algebraMap_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hw
  exact ⟨n, Submodule.mem_sup.2 ⟨_, ⟨w, rfl⟩, _, neg_mem hw, by abel⟩⟩

include hd ht hJm hex in
/-- In the local ring at `m`, powers of the maximal ideal kill the cohomology modulo `J`. -/
theorem exists_pow_smul_mem_range_sup_localizedMap (r : Localization.AtPrime m)
    (hr : r ∈ maximalIdeal (Localization.AtPrime m)) (i j k : ℤ) (hij : i + 1 = j)
    (hjk : j + 1 = k) (z : LocalizedModule m.primeCompl (C j))
    (hz : LocalizedModule.map m.primeCompl (d j k) z ∈
      J.map (algebraMap R (Localization.AtPrime m)) •
        (⊤ : Submodule (Localization.AtPrime m) (LocalizedModule m.primeCompl (C k)))) :
    ∃ n : ℕ, r ^ n • z ∈ LinearMap.range (LocalizedModule.map m.primeCompl (d i j)) ⊔
      J.map (algebraMap R (Localization.AtPrime m)) • ⊤ := by
  induction z using LocalizedModule.induction_on with
  | _ x s =>
    rw [LocalizedModule.map_apply_mk] at hz
    obtain ⟨u, hu, hux⟩ := LocalizedModule.exists_smul_mem_of_mk_mem_map_smul_top hz
    obtain ⟨⟨a, t'⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl r
    have ha : a ∈ m := (IsLocalization.AtPrime.mk'_mem_maximal_iff _ m a t').1 hr
    obtain ⟨n, hn⟩ := exists_pow_smul_mem_range_sup d hd ht J hJm hex ha hij hjk
      (z := u • x) (by rwa [map_smul])
    obtain ⟨_, ⟨e, rfl⟩, v, hv, hev⟩ := Submodule.mem_sup.1 hn
    refine ⟨n, Submodule.mem_sup.2 ⟨_, ⟨LocalizedModule.mk e ((⟨u, hu⟩ : m.primeCompl) * (t' ^ n * s)), rfl⟩,
      LocalizedModule.mk v ((⟨u, hu⟩ : m.primeCompl) * (t' ^ n * s)),
      LocalizedModule.mk_mem_map_smul_top hv _, ?_⟩⟩
    rw [← IsLocalization.mk'_pow, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk,
      LocalizedModule.map_apply_mk,
      ← LocalizedModule.mk_cancel_common_left (⟨u, hu⟩ : m.primeCompl) (t' ^ n * s) (a ^ n • x),
      Submonoid.smul_def, smul_comm, ← hev, IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk_eq_mk',
      IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_add]

end CochainFamily
