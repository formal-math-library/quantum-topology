import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.SmoothResolution
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Presentation
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Algebras with an exact linear complex are classical and smooth

A semifree algebra whose `H₀` is of finite type and whose linear complex is exact in positive
degrees with coefficients in every module is, after inverting suitable classes, quasi-isomorphic
to the semifree algebra of equations with split Jacobian. So `H₀` is smooth and there is no
homology in positive degrees.

* `DerivedGeometry.Koszul.smooth_and_exact_of_linearDWith`: the statement;
* `DerivedGeometry.Koszul.smooth_and_exact_iff_linearDWith`: with the converse.
-/

universe u

open CategoryTheory CommDGAlgCat MvPolynomial

namespace DerivedGeometry.Koszul

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}

/-- A map with acyclic linear fibre is a quasi-isomorphism in every degree. -/
theorem homology_bijective_of_hasAcyclicLinearFibre {B : CommDGAlgCat.{u} k}
    (GA : FreeGenerators A) {GB : FreeGenerators B} {φ : B ⟶ A}
    (h : HasAcyclicLinearFibre φ GB) :
    (∀ (i : ℤ), ∀ b ∈ B.obj.deg i, B.obj.d b = 0 → ∀ a ∈ A.obj.deg (i + 1),
      φ.hom.toAlgHom b = A.obj.d a → ∃ c ∈ B.obj.deg (i + 1), B.obj.d c = b) ∧
    ∀ (i : ℤ), ∀ a ∈ A.obj.deg i, A.obj.d a = 0 →
      ∃ b ∈ B.obj.deg i, B.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg (i + 1),
        a = φ.hom.toAlgHom b + A.obj.d c := by
  refine ⟨fun i b hb hdb a ha hba => ?_, fun i a ha hda => ?_⟩
  · rcases lt_or_ge i 0 with hi | hi
    · exact ⟨0, zero_mem _, by rw [map_zero, GB.eq_zero_of_neg hi hb]⟩
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      exact HasAcyclicLinearFibre.exists_primitive GA h q hb hdb ha hba
  · rcases lt_or_ge i 0 with hi | hi
    · exact ⟨0, zero_mem _, map_zero _, 0, zero_mem _,
        by rw [map_zero, map_zero, add_zero, GA.eq_zero_of_neg hi ha]⟩
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      exact HasAcyclicLinearFibre.exists_cycle_lift GA h q ha hda

variable [IsNoetherianRing k]

/-- **Exactness of the linear complex forces smoothness and the vanishing of higher homology.** -/
theorem smooth_and_exact_of_linearDWith (G : FreeGenerators A)
    [Algebra.FiniteType k A.zeroHomology]
    (hL : ∀ (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] (d : ℕ), 1 ≤ d →
      ∀ z : G.Index →₀ N, (∀ i, G.degree i ≠ d → z i = 0) → G.linearDWith N z = 0 →
        ∃ w : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith N w = z) :
    Algebra.Smooth k A.zeroHomology ∧
      ∀ q : ℕ, 1 ≤ q → ∀ z ∈ A.obj.deg q, A.obj.d z = 0 →
        ∃ w ∈ A.obj.deg ((q : ℤ) + 1), A.obj.d w = z := by
  classical
  have hsurj0 : Function.Surjective A.toZeroHomology := Ideal.Quotient.mk_surjective
  obtain ⟨n, π, hπ⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.1
      (inferInstance : Algebra.FiniteType k A.zeroHomology)
  have : IsNoetherianRing A.zeroHomology := isNoetherianRing_of_surjective _ _ π.toRingHom hπ
  choose x hx using fun l => hsurj0 (π (X l))
  have hclass : Function.Surjective (Presentation.classMap x) := by
    rw [show Presentation.classMap x = π from MvPolynomial.algHom_ext fun l => by
      show A.toZeroHomology (aeval x (X l)) = _
      rw [aeval_X]
      exact hx l]
    exact hπ
  have hexact : Amplitude.IsExactAfterTensor G :=
    Amplitude.isExactAfterTensor G fun N _ _ d hd => hL N d (by omega)
  have hfin : Amplitude.IsFiniteDegreeOne G := by
    refine ⟨0, Fin.elim0, fun j => j.elim0, fun w hw hdw => ?_⟩
    obtain ⟨η, hη, hηw⟩ := hL A.zeroHomology 1 le_rfl w ((G.mem_linearPiece).1 hw)
      (by rw [G.linearDWith_self]; exact hdw)
    refine ⟨Fin.elim0, η, (G.mem_linearPiece).2 hη, ?_⟩
    rw [G.linearDWith_self] at hηw
    simp [hηw]
  -- near every prime
  have hloc : ∀ p : PrimeSpectrum A.zeroHomology, ∃ a : A.zeroCycles,
      A.toZeroHomology a ∉ p.asIdeal ∧
        Algebra.Smooth k (Localization.Away (A.toZeroHomology a)) ∧
          ∀ q : ℕ, 1 ≤ q → ∀ z ∈ (Localisation.algebra a).obj.deg q,
            (Localisation.algebra a).obj.d z = 0 →
              ∃ w ∈ (Localisation.algebra a).obj.deg ((q : ℤ) + 1),
                (Localisation.algebra a).obj.d w = z := by
    intro p
    obtain ⟨g, hg, ⟨P⟩⟩ := Amplitude.exists_splitPairs G x hclass hexact hfin p.asIdeal
    obtain ⟨a, rfl⟩ := hsurj0 g
    obtain ⟨M, f, φ, hbij, hφ⟩ := Localisation.exists_koszul_map a G x hclass P
    obtain ⟨hinj, hsurj⟩ :=
      homology_bijective_of_hasAcyclicLinearFibre (Localisation.generators a G) hφ
    obtain ⟨r, H, h₀, h₁, ri, rs⟩ := exists_quasiInverse (Localisation.generators a G) hinj hsurj
    obtain ⟨r', H', h₀', h₁', -⟩ := exists_quasiInverse (generators f) ri rs
    obtain ⟨Q, hQ⟩ := exists_mul_eq_one_of_linearDWith f fun N _ _ z hz hzd =>
      exists_linearDWith_eq_of_retraction (generators f) (Localisation.generators a G) h₀' h₁'
        (c := 1) (fun L _ _ d hd =>
          Localisation.exists_linearDWith_eq_generators a G hd (fun K _ _ => hL K d hd) L)
        N 1 le_rfl z hz hzd
    obtain ⟨e⟩ := Localisation.nonempty_zeroHomology_algEquiv (k := k) a G
    have : Algebra.Smooth k (algebra f).zeroHomology :=
      smooth_of_mul_eq_one f (classMap_surjective f) (ker_classMap f) hQ
    refine ⟨a, hg,
      Algebra.Smooth.of_equiv ((AlgEquiv.ofBijective (mapZeroHomology φ) hbij).trans e.symm),
      fun q hq z hz hdz => ?_⟩
    obtain ⟨b, hb, hdb, c, hc, hzb⟩ := hsurj q z hz hdz
    obtain ⟨w, hw, hdw⟩ := exists_d_eq_of_mul_eq_one f (classMap_surjective f) (ker_classMap f)
      hQ hq hb hdb
    exact ⟨φ.hom.toAlgHom w + c, add_mem (φ.hom.map_mem hw) hc,
      by rw [map_add, ← φ.hom.map_d, hdw, ← hzb]⟩
  choose a ha hsm hac using hloc
  have hspan : Ideal.span (Set.range fun p => A.toZeroHomology (a p)) = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    exact ha ⟨M, hM.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  refine ⟨?_, fun q hq z hz hdz =>
    Localisation.exists_d_eq_of_span a hspan (fun p => hac p q hq) hz hdz⟩
  refine (RingHom.smooth_algebraMap (R := k) (S := A.zeroHomology)).1
    (RingHom.Smooth.ofLocalizationSpanTarget _ _ hspan ?_)
  rintro ⟨_, p, rfl⟩
  rw [← IsScalarTower.algebraMap_eq]
  exact RingHom.smooth_algebraMap.2 (hsm p)

/-- For `H₀` of finite type, the linear complex is exact in positive degrees with coefficients in
every module exactly when `H₀` is smooth and there is no higher homology. -/
theorem smooth_and_exact_iff_linearDWith (G : FreeGenerators A)
    [Algebra.FiniteType k A.zeroHomology] :
    (Algebra.Smooth k A.zeroHomology ∧
        ∀ q : ℕ, 1 ≤ q → ∀ z ∈ A.obj.deg q, A.obj.d z = 0 →
          ∃ w ∈ A.obj.deg ((q : ℤ) + 1), A.obj.d w = z) ↔
      ∀ (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] (d : ℕ), 1 ≤ d →
        ∀ z : G.Index →₀ N, (∀ i, G.degree i ≠ d → z i = 0) → G.linearDWith N z = 0 →
          ∃ w : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith N w = z :=
  ⟨fun h N _ _ _ hd z hz hzd =>
    have := h.1
    exists_linearDWith_eq_of_smooth G h.2 N hd z hz hzd,
    smooth_and_exact_of_linearDWith G⟩

end DerivedGeometry.Koszul
