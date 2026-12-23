import Canon.ClassicalLanglands.AffineFppf
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Tests for the fppf topology on affine schemes

A faithfully flat algebra of finite presentation covers, for instance `k → k[X]`.  Conversely every
covering reaches every field-valued point after enlarging the field, so the empty sieve does not
cover `Spec k` and the punctured line does not cover the line.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.AffineFppfTests

open Scheme

variable (k : CommRingCat.{u})

/-- A faithfully flat algebra map of finite presentation gives a covering. -/
theorem mem_of_faithfullyFlat {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (hf : f.hom.toRingHom.FaithfullyFlat) (hfp : f.hom.toRingHom.FinitePresentation) :
    Sieve.generate (Presieve.singleton f.op) ∈ affineFppfTopology k (op R) := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [Precoverage.mem_comap_iff, Presieve.map_singleton]
  let g := Spec.map (CommRingCat.ofHom f.hom.toRingHom)
  have h := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hf
  have : Flat g := (HasRingHomProperty.Spec_iff (P := @Flat)).2 h.1
  have : LocallyOfFinitePresentation g :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 hfp
  have : Surjective g := ⟨h.2⟩
  exact Hom.singleton_mem_fppfPrecoverage g

/-- The affine line covers the point. -/
theorem line_mem (F : Type u) [Field F] :
    let k : CommRingCat.{u} := CommRingCat.of F
    Sieve.generate (Presieve.singleton (CommAlgCat.ofHom (R := k)
        (Algebra.ofId F (Polynomial F))).op) ∈
      affineFppfTopology k (op (CommAlgCat.of k F)) := by
  intro k
  exact mem_of_faithfullyFlat k _ (RingHom.faithfullyFlat_algebraMap_iff.2
    (inferInstanceAs (Module.FaithfullyFlat F (Polynomial F))))
    (RingHom.finitePresentation_algebraMap.2 inferInstance)

/-- The complex numbers cover the point over the real numbers, though they have no real point: a
covering need not have a section. -/
theorem complex_mem :
    let k : CommRingCat.{0} := CommRingCat.of ℝ
    Sieve.generate (Presieve.singleton (CommAlgCat.ofHom (R := k) (Algebra.ofId ℝ ℂ)).op) ∈
      affineFppfTopology k (op (CommAlgCat.of k ℝ)) := by
  intro k
  exact mem_of_faithfullyFlat k _ (RingHom.faithfullyFlat_algebraMap_iff.2
    (inferInstanceAs (Module.FaithfullyFlat ℝ ℂ)))
    (RingHom.finitePresentation_algebraMap.2 (show Algebra.FinitePresentation ℝ ℂ from
      Algebra.FinitePresentation.of_finiteType.1 (Module.Finite.finiteType (R := ℝ) ℂ)))

variable {k}

/-- The point of the spectrum of a field. -/
def closedPoint' (K : CommAlgCat.{u} k) (hK : IsField K) : PrimeSpectrum K :=
  ⟨⊥, haveI := hK.isDomain; Ideal.isPrime_bot⟩

/-- Every covering reaches every point with values in a field, after enlarging the field to some
nonzero algebra. -/
theorem exists_arrow_of_mem {X : (CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X}
    (hS : S ∈ affineFppfTopology k X) (K : CommAlgCat.{u} k) (hK : IsField K)
    (ψ : X.unop ⟶ K) :
    ∃ (A : CommAlgCat.{u} k) (_ : Nontrivial A) (j : K ⟶ A) (Y : (CommAlgCat.{u} k)ᵒᵖ)
      (f : Y ⟶ X) (g : Y.unop ⟶ A), S f ∧ f.unop ≫ g = ψ ≫ j := by
  induction hS generalizing K with
  | of X R hR =>
    obtain ⟨hsurj, -⟩ : R.map _ ∈ Scheme.fppfPrecoverage _ := hR
    let p : PrimeSpectrum X.unop := ⟨RingHom.ker ψ.hom.toRingHom,
      haveI := hK.isDomain
      RingHom.ker_isPrime _⟩
    obtain ⟨Z, g, hg, q, hq⟩ := hsurj p
    cases hg with
    | of hg =>
    cases hg with
    | @of Y f h =>
      let := f.unop.hom.toRingHom.toAlgebra
      let := ψ.hom.toRingHom.toAlgebra
      have : IsScalarTower k X.unop K := IsScalarTower.of_algebraMap_eq fun c =>
        (ψ.hom.commutes c).symm
      have : IsScalarTower k X.unop Y.unop := IsScalarTower.of_algebraMap_eq fun c =>
        (f.unop.hom.commutes c).symm
      have hA : Nontrivial (TensorProduct X.unop Y.unop K) := by
        obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
          (f := Spec.map (CommRingCat.ofHom (algebraMap X.unop Y.unop)))
          (g := Spec.map (CommRingCat.ofHom (algebraMap X.unop K))) q
          (closedPoint' K hK) (hq.trans (PrimeSpectrum.ext (by
              change RingHom.ker ψ.hom.toRingHom =
                Ideal.comap (algebraMap X.unop K) (closedPoint' K hK).asIdeal
              rw [RingHom.algebraMap_toAlgebra]
              exact RingHom.ker_eq_comap_bot ψ.hom.toRingHom)))
        exact PrimeSpectrum.nonempty_iff_nontrivial.1
          ⟨(pullbackSpecIso X.unop Y.unop K).hom z⟩
      refine ⟨CommAlgCat.of k (TensorProduct X.unop Y.unop K), hA,
        CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight : (K : Type u) →ₐ[X.unop] _).restrictScalars k),
        Y, f, CommAlgCat.ofHom
          ((Algebra.TensorProduct.includeLeft : (Y.unop : Type u) →ₐ[X.unop] _).restrictScalars k),
        Sieve.le_generate _ _ _ h, ?_⟩
      ext a
      exact ((Algebra.TensorProduct.includeLeft :
          (Y.unop : Type u) →ₐ[X.unop] TensorProduct X.unop Y.unop K).commutes a).trans
        ((Algebra.TensorProduct.includeRight :
          (K : Type u) →ₐ[X.unop] TensorProduct X.unop Y.unop K).commutes a).symm
  | top X => exact ⟨K, hK.toField.toNontrivial, 𝟙 K, X, 𝟙 X, ψ, trivial, by simp⟩
  | pullback X S _ Y f ih =>
    obtain ⟨A, hA, j, Z, g, φ, hg, hφ⟩ := ih K hK (f.unop ≫ ψ)
    exact ⟨A, hA, j, op A, (ψ ≫ j).op, 𝟙 A, by
      have h : (ψ ≫ j).op ≫ f = φ.op ≫ g := Quiver.Hom.unop_inj (by simpa using hφ.symm)
      change S _
      exact h ▸ S.downward_closed hg _, by simp⟩
  | transitive X S R _ _ ih₁ ih₂ =>
    obtain ⟨A, hA, j, Y, f, g, hf, hg⟩ := ih₁ K hK ψ
    obtain ⟨m, hm⟩ := Ideal.exists_maximal A
    obtain ⟨B, hB, i, Z, e, φ, he, hφ⟩ := ih₂ hf (CommAlgCat.of k (A ⧸ m))
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm)
      (g ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m))
    exact ⟨B, hB, j ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m) ≫ i, Z, e ≫ f, φ, he, by
      simp only [unop_comp, Category.assoc, hφ]
      simp only [← Category.assoc, hg]⟩

/-- The empty sieve does not cover the spectrum of a field. -/
theorem bot_not_mem (K : CommAlgCat.{u} k) (hK : IsField K) :
    (⊥ : Sieve (op K)) ∉ affineFppfTopology k (op K) := fun h =>
  let ⟨_, _, _, _, _, _, hf, _⟩ := exists_arrow_of_mem h K hK (𝟙 K)
  hf

/-- The punctured line does not cover the line: it misses the origin. -/
theorem puncturedLine_not_mem (F : Type u) [Field F] :
    let k : CommRingCat.{u} := CommRingCat.of F
    Sieve.generate (Presieve.singleton (CommAlgCat.ofHom (R := k)
        (IsScalarTower.toAlgHom F (Polynomial F)
          (Localization.Away (Polynomial.X : Polynomial F)))).op) ∉
      affineFppfTopology k (op (CommAlgCat.of k (Polynomial F))) := by
  intro k h
  obtain ⟨A, hA, j, Y, f, g, ⟨Z, e, _, hs, he⟩, hg⟩ := exists_arrow_of_mem h
    (CommAlgCat.of k F) (Field.toIsField F) (CommAlgCat.ofHom (Polynomial.aeval (0 : F)))
  cases hs
  have h1 : IsUnit ((f.unop ≫ g).hom (Polynomial.X : Polynomial F)) := by
    rw [← he]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Polynomial.X : Polynomial F))
      (Polynomial.X : Polynomial F)).map (e.unop ≫ g).hom
  rw [hg] at h1
  refine not_isUnit_zero (M₀ := A) ?_
  simp at h1

/-- Every covering reaches every point with values in a field that is finite over a base field,
after a finite enlargement of the field: this uses that coverings are locally of finite
presentation. -/
theorem exists_finite_arrow_of_mem (F : Type u) [Field F]
    {X : (CommAlgCat.{u} (CommRingCat.of F))ᵒᵖ} {S : Sieve X}
    (hS : S ∈ affineFppfTopology (CommRingCat.of F) X) (K : CommAlgCat.{u} (CommRingCat.of F))
    (hK : IsField K) (hfin : Module.Finite (CommRingCat.of F) K) (ψ : X.unop ⟶ K) :
    ∃ (A : CommAlgCat.{u} (CommRingCat.of F)) (_ : IsField A)
      (_ : Module.Finite (CommRingCat.of F) A) (j : K ⟶ A)
      (Y : (CommAlgCat.{u} (CommRingCat.of F))ᵒᵖ) (f : Y ⟶ X) (g : Y.unop ⟶ A),
      S f ∧ f.unop ≫ g = ψ ≫ j := by
  induction hS generalizing K with
  | of X R hR =>
    obtain ⟨hsurj, hP⟩ : R.map _ ∈ Scheme.fppfPrecoverage _ := hR
    let p : PrimeSpectrum X.unop := ⟨RingHom.ker ψ.hom.toRingHom,
      haveI := hK.isDomain
      RingHom.ker_isPrime _⟩
    obtain ⟨Z, g, hg, q, hq⟩ := hsurj p
    cases hg with
    | of hg =>
    have hlfp := (hP hg).2
    cases hg with
    | @of Y f h =>
      have hfp : f.unop.hom.toRingHom.FinitePresentation :=
        (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).1 hlfp
      let := f.unop.hom.toRingHom.toAlgebra
      let := ψ.hom.toRingHom.toAlgebra
      have : IsScalarTower (CommRingCat.of F) X.unop K := IsScalarTower.of_algebraMap_eq fun c =>
        (ψ.hom.commutes c).symm
      have : IsScalarTower (CommRingCat.of F) X.unop Y.unop :=
        IsScalarTower.of_algebraMap_eq fun c => (f.unop.hom.commutes c).symm
      have : Algebra.FinitePresentation X.unop Y.unop := hfp
      have hA : Nontrivial (TensorProduct X.unop K Y.unop) := by
        obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
          (f := Spec.map (CommRingCat.ofHom (algebraMap X.unop K)))
          (g := Spec.map (CommRingCat.ofHom (algebraMap X.unop Y.unop)))
          (closedPoint' K hK) q ((hq.trans (PrimeSpectrum.ext (by
              change RingHom.ker ψ.hom.toRingHom =
                Ideal.comap (algebraMap X.unop K) (closedPoint' K hK).asIdeal
              rw [RingHom.algebraMap_toAlgebra]
              exact RingHom.ker_eq_comap_bot ψ.hom.toRingHom))).symm)
        exact PrimeSpectrum.nonempty_iff_nontrivial.1
          ⟨(pullbackSpecIso X.unop K Y.unop).hom z⟩
      obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct X.unop K Y.unop)
      let L := TensorProduct X.unop K Y.unop ⧸ m
      let : Field L := Ideal.Quotient.field m
      let : Field K := hK.toField
      have : Algebra.FiniteType K L :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) Ideal.Quotient.mk_surjective
      have : Module.Finite K L := finite_of_finite_type_of_isJacobsonRing K L
      exact ⟨CommAlgCat.of (CommRingCat.of F) L, Field.toIsField L, Module.Finite.trans K L,
        CommAlgCat.ofHom ((Ideal.Quotient.mkₐ (CommRingCat.of F) m).comp
          ((Algebra.TensorProduct.includeLeft :
            (K : Type u) →ₐ[X.unop] TensorProduct X.unop K Y.unop).restrictScalars _)),
        Y, f, CommAlgCat.ofHom ((Ideal.Quotient.mkₐ (CommRingCat.of F) m).comp
          ((Algebra.TensorProduct.includeRight :
            (Y.unop : Type u) →ₐ[X.unop] TensorProduct X.unop K Y.unop).restrictScalars _)),
        Sieve.le_generate _ _ _ h, CommAlgCat.hom_ext (AlgHom.ext fun a =>
          congrArg (Ideal.Quotient.mk m) (((Algebra.TensorProduct.includeRight :
              (Y.unop : Type u) →ₐ[X.unop] TensorProduct X.unop K Y.unop).commutes a).trans
            ((Algebra.TensorProduct.includeLeft :
              (K : Type u) →ₐ[X.unop] TensorProduct X.unop K Y.unop).commutes a).symm))⟩
  | top X => exact ⟨K, hK, hfin, 𝟙 K, X, 𝟙 X, ψ, trivial, by simp⟩
  | pullback X S _ Y f ih =>
    obtain ⟨A, hA, hA', j, Z, g, φ, hg, hφ⟩ := ih K hK hfin (f.unop ≫ ψ)
    exact ⟨A, hA, hA', j, op A, (ψ ≫ j).op, 𝟙 A, by
      have h : (ψ ≫ j).op ≫ f = φ.op ≫ g := Quiver.Hom.unop_inj (by simpa using hφ.symm)
      change S _
      exact h ▸ S.downward_closed hg _, by simp⟩
  | transitive X S R _ _ ih₁ ih₂ =>
    obtain ⟨A, hA, hA', j, Y, f, g, hf, hg⟩ := ih₁ K hK hfin ψ
    obtain ⟨B, hB, hB', i, Z, e, φ, he, hφ⟩ := ih₂ hf A hA hA' g
    exact ⟨B, hB, hB', j ≫ i, Z, e ≫ f, φ, he, by
      simp only [unop_comp, Category.assoc, hφ]
      simp only [← Category.assoc, hg]⟩

/-- A faithfully flat map that is not of finite presentation need not cover: the rational
functions do not cover the point. -/
theorem fractionField_not_mem (F : Type u) [Field F] :
    let k : CommRingCat.{u} := CommRingCat.of F
    Sieve.generate (Presieve.singleton (CommAlgCat.ofHom (R := k)
        (Algebra.ofId F (FractionRing (Polynomial F)))).op) ∉
      affineFppfTopology k (op (CommAlgCat.of k F)) := by
  intro k h
  obtain ⟨A, hA, hA', j, Y, f, g, ⟨Z, e, _, hs, he⟩, -⟩ := exists_finite_arrow_of_mem F h
    (CommAlgCat.of k F) (Field.toIsField F) (inferInstanceAs (Module.Finite F F)) (𝟙 _)
  cases hs
  let φ : FractionRing (Polynomial F) →ₐ[F] A := (e.unop ≫ g).hom
  let := hA.toField.toNontrivial
  have : Module.Finite F (FractionRing (Polynomial F)) :=
    Module.Finite.of_injective φ.toLinearMap φ.toRingHom.injective
  have : Module.Finite F (Polynomial F) := Module.Finite.of_injective
    (IsScalarTower.toAlgHom F (Polynomial F) (FractionRing (Polynomial F))).toLinearMap
    (IsFractionRing.injective _ _)
  exact Polynomial.not_finite this

/-- A prime ideal of `F × F` is the kernel of a projection. -/
theorem prod_asIdeal (F : Type u) [Field F] (p : PrimeSpectrum (F × F)) :
    ∃ i : Bool, p.asIdeal =
      (⊥ : Ideal F).comap (cond i (RingHom.fst F F) (RingHom.snd F F)) := by
  by_cases hp : ((1, 0) : F × F) ∈ p.asIdeal
  · refine ⟨false, Ideal.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · by_contra h2
      refine p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      have : (1 : F × F) = (1, 0) + (0, x.2⁻¹) * x := by
        ext <;> simp [show x.2 ≠ 0 from h2]
      rw [this]
      exact Ideal.add_mem _ hp (Ideal.mul_mem_left _ _ hx)
    · have hx' : x = (x.1, 0) * (1, 0) := by
        ext
        · simp
        · simpa using (show x.2 = 0 from hx)
      rw [hx']
      exact Ideal.mul_mem_left _ _ hp
  · refine ⟨true, Ideal.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · by_contra h1
      refine hp ?_
      have : ((1, 0) : F × F) = (x.1⁻¹, 0) * x := by
        ext
        · exact (inv_mul_cancel₀ (show x.1 ≠ 0 from h1)).symm
        · simp
      rw [this]
      exact Ideal.mul_mem_left _ _ hx
    · refine (p.isPrime.mem_or_mem ?_).resolve_right hp
      have : x * (1, 0) = (0 : F × F) := by
        ext <;> simp [show x.1 = 0 from hx]
      rw [this]
      exact zero_mem _

/-- The two projections of `F × F` on its factors. -/
def factorMap (F : Type u) [Field F] (i : Bool) :
    CommAlgCat.of (CommRingCat.of F) (F × F) ⟶ CommAlgCat.of (CommRingCat.of F) F :=
  CommAlgCat.ofHom (cond i (AlgHom.fst F F F) (AlgHom.snd F F F))

/-- Two points cover their union as a family, and neither of them alone does. -/
theorem twoPoints_mem (F : Type u) [Field F] :
    let k : CommRingCat.{u} := CommRingCat.of F
    Sieve.generate (Presieve.ofArrows _ fun i => (factorMap F i).op) ∈
        affineFppfTopology k (op (CommAlgCat.of k (F × F))) ∧
      ∀ i, Sieve.generate (Presieve.singleton (factorMap F i).op) ∉
        affineFppfTopology k (op (CommAlgCat.of k (F × F))) := by
  intro k
  refine ⟨Precoverage.generate_mem_toGrothendieck ?_, fun i h => ?_⟩
  · rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    refine (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun p => ?_, fun i => ?_⟩
    · obtain ⟨i, hi⟩ := prod_asIdeal F (p : PrimeSpectrum (F × F))
      refine ⟨i, (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum F), PrimeSpectrum.ext ?_⟩
      cases i <;> exact hi.symm
    · cases i
      · let := (RingHom.snd F F).toAlgebra
        have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (RingHom.snd F F))) :=
          IsOpenImmersion.of_isLocalization (0, 1)
        exact ⟨inferInstanceAs (Flat (Spec.map (CommRingCat.ofHom (RingHom.snd F F)))),
          inferInstanceAs (LocallyOfFinitePresentation
            (Spec.map (CommRingCat.ofHom (RingHom.snd F F))))⟩
      · let := (RingHom.fst F F).toAlgebra
        have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (RingHom.fst F F))) :=
          IsOpenImmersion.of_isLocalization (1, 0)
        exact ⟨inferInstanceAs (Flat (Spec.map (CommRingCat.ofHom (RingHom.fst F F)))),
          inferInstanceAs (LocallyOfFinitePresentation
            (Spec.map (CommRingCat.ofHom (RingHom.fst F F))))⟩
  · obtain ⟨A, hA, j, Y, f, g, ⟨Z, e, _, hs, he⟩, hg⟩ := exists_arrow_of_mem h
      (CommAlgCat.of k F) (Field.toIsField F) (factorMap F (!i))
    cases hs
    have h1 := congrArg (fun φ => φ.hom (cond i ((0, 1) : F × F) (1, 0))) hg
    rw [← he] at h1
    cases i <;> simp [factorMap] at h1

/-- A covering detects elements, after any change of base: this uses that coverings are flat. -/
theorem eq_zero_of_mem {X : (CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X}
    (hS : S ∈ affineFppfTopology k X) {Y : (CommAlgCat.{u} k)ᵒᵖ} (f : Y ⟶ X) (a : Y.unop)
    (h : ∀ (Z : (CommAlgCat.{u} k)ᵒᵖ) (g : Z ⟶ Y), S (g ≫ f) → g.unop.hom a = 0) : a = 0 := by
  induction hS generalizing Y with
  | of X R hR =>
    obtain ⟨hsurj, hP⟩ : R.map _ ∈ Scheme.fppfPrecoverage _ := hR
    by_contra ha
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (LinearMap.ker (LinearMap.mulLeft Y.unop a))
      ((Ideal.ne_top_iff_one _).2 fun h1 => ha (by simpa using h1))
    obtain ⟨W, g, hg, q, hq⟩ := hsurj
      (PrimeSpectrum.comap f.unop.hom.toRingHom ⟨m, hm.isPrime⟩)
    cases hg with
    | of hg =>
    have hflat := (hP hg).1
    cases hg with
    | @of Z e he =>
      let := f.unop.hom.toRingHom.toAlgebra
      let := e.unop.hom.toRingHom.toAlgebra
      have : IsScalarTower k X.unop Y.unop := IsScalarTower.of_algebraMap_eq fun c =>
        (f.unop.hom.commutes c).symm
      have : IsScalarTower k X.unop Z.unop := IsScalarTower.of_algebraMap_eq fun c =>
        (e.unop.hom.commutes c).symm
      have : Module.Flat X.unop Z.unop := (HasRingHomProperty.Spec_iff (P := @Flat)).1 hflat
      let T := TensorProduct X.unop Y.unop Z.unop
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := Spec.map (CommRingCat.ofHom (algebraMap X.unop Y.unop)))
        (g := Spec.map (CommRingCat.ofHom (algebraMap X.unop Z.unop)))
        (⟨m, hm.isPrime⟩ : PrimeSpectrum Y.unop) q hq.symm
      let n : PrimeSpectrum T := (pullbackSpecIso X.unop Y.unop Z.unop).hom z
      have hn : n.asIdeal.comap (algebraMap Y.unop T) = m := by
        have h1 := congrArg (fun φ => φ z)
          (pullbackSpecIso_hom_fst X.unop Y.unop Z.unop)
        exact congrArg PrimeSpectrum.asIdeal (h1.trans hz)
      have h0 : algebraMap Y.unop T a = 0 := by
        refine h (op (CommAlgCat.of k T)) (CommAlgCat.ofHom
          ((Algebra.TensorProduct.includeLeft : (Y.unop : Type u) →ₐ[X.unop] T).restrictScalars
            k)).op ?_
        refine ⟨Z, (CommAlgCat.ofHom
          ((Algebra.TensorProduct.includeRight : (Z.unop : Type u) →ₐ[X.unop] T).restrictScalars
            k)).op, e, he, Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun c => ?_))⟩
        exact ((Algebra.TensorProduct.includeRight : (Z.unop : Type u) →ₐ[X.unop] T).commutes
          c).trans ((Algebra.TensorProduct.includeLeft : (Y.unop : Type u) →ₐ[X.unop] T).commutes
            c).symm
      obtain ⟨l, c, y, hy, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
        (R := Y.unop) (M := T) (f := fun _ : Unit => a) (x := fun _ => (1 : T))
        (by simpa [Algebra.smul_def] using h0)
      refine n.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      rw [show (1 : T) = _ from hy ()]
      refine Ideal.sum_mem _ fun j _ => ?_
      rw [Algebra.smul_def]
      refine Ideal.mul_mem_right _ _ (Ideal.mem_comap.1 (hn.symm ▸ hle ?_))
      simpa using hc j
  | top X => simpa using h Y (𝟙 Y) trivial
  | pullback X S _ X' f' ih => exact ih (f ≫ f') a fun Z g hg => h Z g (by
      change S _
      simpa using hg)
  | transitive X S R _ _ ih₁ ih₂ =>
    refine ih₁ f a fun Z g hg => ih₂ hg (𝟙 Z) _ fun Z' g' hg' => ?_
    have hR' : R (g' ≫ g ≫ f) := by simpa using hg'
    simpa using h Z' (g' ≫ g) (by simpa using hR')

/-- A surjective map of finite presentation that is not flat need not cover: the reduced point
does not cover the thick point. -/
theorem reducedPoint_not_mem (F : Type u) [Field F] :
    let k : CommRingCat.{u} := CommRingCat.of F
    Sieve.generate (Presieve.singleton (CommAlgCat.ofHom (R := k)
        (DualNumber.lift ⟨(Algebra.ofId F F, 0), by simp, by simp⟩ :
          DualNumber F →ₐ[F] F)).op) ∉
      affineFppfTopology k (op (CommAlgCat.of k (DualNumber F))) := by
  intro k h
  have h0 := eq_zero_of_mem h (𝟙 _) (DualNumber.eps : DualNumber F) fun Z g hg => by
    obtain ⟨W, e, _, hs, he⟩ := hg
    cases hs
    rw [show g = _ from (Category.comp_id g).symm.trans he.symm]
    simp
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h0 : (1 : F) = 0)

end AlgebraicGeometry.AffineFppfTests

end
