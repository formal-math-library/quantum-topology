import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.QuasiIsomorphism
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Classical
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.LinearExactness
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.LocalPresentation
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Acyclic
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Locality

/-!
# The linear complex of a resolution of a smooth algebra

A semifree algebra without higher homology whose `H₀` is smooth is, after inverting suitable
classes, quasi-isomorphic to the semifree algebra of equations with split Jacobian. So its linear
complex is exact in positive degrees with coefficients in every module.

* `DerivedGeometry.Koszul.exists_quasiIso`: the local comparison;
* `DerivedGeometry.Koszul.exists_linearDWith_eq_of_smooth`: the exactness.
-/

universe u

open CategoryTheory CommDGAlgCat MvPolynomial

namespace DerivedGeometry.Koszul

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}

/-- An algebra without higher homology is quasi-isomorphic to any algebra of equations without
higher homology that has the same `H₀`. -/
theorem exists_quasiIso (G : FreeGenerators A) {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)
    (e : (algebra f).zeroHomology ≃ₐ[k] A.zeroHomology)
    (hA : ∀ q : ℕ, 1 ≤ q → ∀ z ∈ A.obj.deg q, A.obj.d z = 0 →
      ∃ w ∈ A.obj.deg ((q : ℤ) + 1), A.obj.d w = z)
    (hf : ∀ q : ℕ, 1 ≤ q → ∀ z ∈ (algebra f).obj.deg q, (algebra f).obj.d z = 0 →
      ∃ w ∈ (algebra f).obj.deg ((q : ℤ) + 1), (algebra f).obj.d w = z) :
    ∃ φ : algebra f ⟶ A,
      (∀ (i : ℤ), ∀ b ∈ (algebra f).obj.deg i, (algebra f).obj.d b = 0 →
        ∀ a ∈ A.obj.deg (i + 1), φ.hom.toAlgHom b = A.obj.d a →
          ∃ c ∈ (algebra f).obj.deg (i + 1), (algebra f).obj.d c = b) ∧
      ∀ (i : ℤ), ∀ a ∈ A.obj.deg i, A.obj.d a = 0 →
        ∃ b ∈ (algebra f).obj.deg i, (algebra f).obj.d b = 0 ∧ ∃ c ∈ A.obj.deg (i + 1),
          a = φ.hom.toAlgHom b + A.obj.d c := by
  have hsurj0 : Function.Surjective A.toZeroHomology := Ideal.Quotient.mk_surjective
  choose x hx using fun l => hsurj0 (e (Presentation.classMap (coordinate f) (X l)))
  have hxe : ∀ p, Presentation.classMap x p = e (Presentation.classMap (coordinate f) p) :=
    fun p => DFunLike.congr_fun (show Presentation.classMap x =
      e.toAlgHom.comp (Presentation.classMap (coordinate f)) from MvPolynomial.algHom_ext fun l => by
        show A.toZeroHomology (aeval x (X l)) = _
        rw [aeval_X]
        exact hx l) p
  have hbound : ∀ j, ∃ y ∈ A.obj.deg 1, A.obj.d y = Presentation.substitution x (f j) := fun j => by
    have h : Presentation.classMap (coordinate f) (f j) = 0 := by
      rw [← RingHom.mem_ker, ker_classMap f]
      exact Ideal.subset_span ⟨j, rfl⟩
    have h' := hxe (f j)
    rw [h, map_zero] at h'
    exact Ideal.Quotient.eq_zero_iff_mem.1 h'
  choose y hy hdy using hbound
  obtain ⟨φ, hφ, -⟩ := exists_hom f x y hy hdy
  have hcomp : ∀ p, φ.hom.toAlgHom (Presentation.substitution (coordinate f) p) =
      Presentation.substitution x p := fun p =>
    DFunLike.congr_fun (show φ.hom.toAlgHom.comp (Presentation.substitution (coordinate f)) =
      Presentation.substitution x from MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, Presentation.substitution_X, Presentation.substitution_X]
        exact hφ l) p
  -- on `H₀` the map is the given isomorphism
  have hzero : ∀ b ∈ (algebra f).obj.deg 0,
      G.classZero (φ.hom.toAlgHom b) = e ((generators f).classZero b) := fun b _ => by
    obtain ⟨p, hp⟩ := classMap_surjective f ((generators f).classZero b)
    rw [classZero_map G (generators f) φ, ← hp, ← hxe,
      ← Presentation.classZero_substitution (generators f), ← classZero_map G (generators f) φ,
      hcomp, Presentation.classZero_substitution]
  refine ⟨φ, fun i b hb hdb a ha hba => ?_, fun i a ha hda => ?_⟩
  · rcases lt_trichotomy i 0 with hi | rfl | hi
    · exact ⟨0, zero_mem _, by rw [map_zero, (generators f).eq_zero_of_neg hi hb]⟩
    · have h := hzero b hb
      rw [hba, G.classZero_d, eq_comm, map_eq_zero_iff e e.injective,
        (generators f).classZero_eq_zero_iff hb] at h
      obtain ⟨c, hc, hdc⟩ := h
      exact ⟨c, by simpa using hc, hdc⟩
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
      exact hf q (by omega) b hb hdb
  · rcases lt_trichotomy i 0 with hi | rfl | hi
    · exact ⟨0, zero_mem _, map_zero _, 0, zero_mem _,
        by rw [map_zero, map_zero, add_zero, G.eq_zero_of_neg hi ha]⟩
    · obtain ⟨b, hb, hbe⟩ := (generators f).exists_classZero_eq (e.symm (G.classZero a))
      have h : G.classZero (a - φ.hom.toAlgHom b) = 0 := by
        rw [map_sub, hzero b hb, hbe, e.apply_symm_apply, sub_self]
      obtain ⟨c, hc, hdc⟩ := (G.classZero_eq_zero_iff (sub_mem ha (φ.hom.map_mem hb))).1 h
      refine ⟨b, hb, (generators f).eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0)
        ((algebra f).obj.d_mem hb), c, by simpa using hc, ?_⟩
      rw [hdc, add_sub_cancel]
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
      obtain ⟨c, hc, hdc⟩ := hA q (by omega) a ha hda
      exact ⟨0, zero_mem _, map_zero _, c, hc, by rw [map_zero, zero_add, hdc]⟩

variable [IsNoetherianRing k]

/-- **The linear complex of a resolution of a smooth algebra** is exact in positive degrees with
coefficients in every module. -/
theorem exists_linearDWith_eq_of_smooth (G : FreeGenerators A)
    [Algebra.Smooth k A.zeroHomology]
    (hA : ∀ q : ℕ, 1 ≤ q → ∀ z ∈ A.obj.deg q, A.obj.d z = 0 →
      ∃ w ∈ A.obj.deg ((q : ℤ) + 1), A.obj.d w = z)
    (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] {d : ℕ} (hd : 1 ≤ d)
    (z : G.Index →₀ N) (hz : ∀ i, G.degree i ≠ d → z i = 0) (hzd : G.linearDWith N z = 0) :
    ∃ w : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith N w = z := by
  have hsurj0 : Function.Surjective A.toZeroHomology := Ideal.Quotient.mk_surjective
  choose g hg n m f he s hs using fun p : PrimeSpectrum A.zeroHomology =>
    exists_algebra_away (k := k) (B := A.zeroHomology) p.asIdeal
  choose b hb using fun p => hsurj0 (g p)
  have hspan : Ideal.span (Set.range fun p => A.toZeroHomology (b p)) = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    exact hg ⟨M, hM.isPrime⟩ (hle (hb _ ▸ Ideal.subset_span ⟨_, rfl⟩))
  refine Localisation.exists_linearDWith_eq_of_span G b hspan hd (fun p M _ _ => ?_) N z hz hzd
  obtain ⟨hsm, hexact⟩ := (exists_leftInverse_iff_smooth_and_exact (f p)).1 ⟨s p, hs p⟩
  have := hsm.formallySmooth
  obtain ⟨Q, hQ⟩ := exists_mul_eq_one (f p) (classMap_surjective (f p)) (ker_classMap (f p))
    fun z hz hdz => (hexact 1 le_rfl z hz hdz).imp fun _ h => h.2
  obtain ⟨e⟩ := he p
  obtain ⟨e'⟩ := Localisation.nonempty_zeroHomology_algEquiv (k := k) (b p) G
  have hAp : ∀ q : ℕ, 1 ≤ q → ∀ z ∈ (Localisation.algebra (b p)).obj.deg q,
      (Localisation.algebra (b p)).obj.d z = 0 →
        ∃ w ∈ (Localisation.algebra (b p)).obj.deg ((q : ℤ) + 1),
          (Localisation.algebra (b p)).obj.d w = z :=
    fun q hq _ => Localisation.exists_d_eq_algebra (b p) (hA q hq)
  obtain ⟨φ, hinj, hsurj⟩ := exists_quasiIso (Localisation.generators (b p) G) (f p)
    (e.trans ((hb p).symm ▸ e')) hAp hexact
  obtain ⟨r, H, h₀, h₁, -⟩ := exists_quasiInverse (Localisation.generators (b p) G) hinj hsurj
  exact exists_linearDWith_eq_of_retraction (Localisation.generators (b p) G) (generators (f p))
    h₀ h₁ (fun L _ _ e he z hz hzd => exists_linearDWith_eq_of_mul_eq_one (f p) hQ he z hz hzd)
    M d hd

end DerivedGeometry.Koszul
