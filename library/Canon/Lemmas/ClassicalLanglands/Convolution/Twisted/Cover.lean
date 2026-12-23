import Canon.ClassicalLanglands.AffineFppf
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Finite flat families in fppf coverings, and descent of ideals

Every fppf covering sieve of an affine scheme contains a finite jointly surjective family of flat
maps.  Along such a family elements that vanish everywhere vanish, and compatible ideals descend.
-/

noncomputable section

universe u v

open CategoryTheory Opposite TensorProduct

namespace AlgebraicGeometry

/-- Two primes with the same image are the images of a prime of the tensor product. -/
theorem exists_prime_tensorProduct {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (p : PrimeSpectrum A) (q : PrimeSpectrum B)
    (h : PrimeSpectrum.comap (algebraMap R A) p = PrimeSpectrum.comap (algebraMap R B) q) :
    ∃ z : PrimeSpectrum (A ⊗[R] B),
      PrimeSpectrum.comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] B) z = p ∧
      PrimeSpectrum.comap
        (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom z = q := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (g := Spec.map (CommRingCat.ofHom (algebraMap R B))) p q h
  refine ⟨(pullbackSpecIso R A B).hom z, ?_, ?_⟩
  · rw [← hz₁, ← pullbackSpecIso_hom_fst]
    rfl
  · rw [← hz₂, ← pullbackSpecIso_hom_snd]
    rfl

/-- Elements that vanish on the base change to every member of a jointly surjective flat family
vanish. -/
theorem eq_zero_of_forall_tmul_eq_zero {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    {ι : Type v} (S : ι → Type u) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, Module.Flat R (S i)]
    (hsurj : ∀ p : PrimeSpectrum R, ∃ i q, PrimeSpectrum.comap (algebraMap R (S i)) q = p)
    (a : T) (ha : ∀ i, a ⊗ₜ[R] (1 : S i) = 0) : a = 0 := by
  by_contra h
  let A : Ideal T := LinearMap.ker (LinearMap.toSpanSingleton T T a)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal A fun hA => h (by
    have : (1 : T) ∈ A := hA ▸ Submodule.mem_top
    simpa [A] using this)
  obtain ⟨i, q, hq⟩ := hsurj (PrimeSpectrum.comap (algebraMap R T) ⟨m, hm.isPrime⟩)
  obtain ⟨z, hz, -⟩ := exists_prime_tensorProduct (R := R) (⟨m, hm.isPrime⟩ : PrimeSpectrum T) q
    hq.symm
  let : Algebra T (T ⊗[R] S i) := Algebra.TensorProduct.leftAlgebra
  have hrel : ∑ _j : Fin 1, a • (1 : T ⊗[R] S i) = 0 := by
    simpa [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul'] using ha i
  obtain ⟨κ, b, y, hy, hb⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := T) (M := T ⊗[R] S i) hrel
  have h1 : (1 : T ⊗[R] S i) ∈ z.asIdeal := by
    rw [show (1 : T ⊗[R] S i) = _ from hy 0]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ ?_
    have : b 0 j ∈ (PrimeSpectrum.comap
        (Algebra.TensorProduct.includeLeftRingHom : T →+* T ⊗[R] S i) z).asIdeal := by
      rw [hz]
      exact hle (by simpa [A, mul_comm] using hb j)
    exact this
  exact z.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- Ideals on the members of a finite jointly surjective flat family that agree on the overlaps
come from an ideal of the base. -/
theorem exists_ideal_descent {R : Type u} [CommRing R] {ι : Type v} [Finite ι] (S : ι → Type u)
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] [∀ i, Module.Flat R (S i)]
    (J : ∀ i, Ideal (S i))
    (hJ : ∀ i j, (J j).map (Algebra.TensorProduct.includeLeftRingHom : S j →+* S j ⊗[R] S i) ≤
      (J i).map (Algebra.TensorProduct.includeRight : S i →ₐ[R] S j ⊗[R] S i).toRingHom) :
    ∃ I : Ideal R, ∀ j, I.map (algebraMap R (S j)) = J j := by
  classical
  cases nonempty_fintype ι
  let I : Ideal R := ⨅ i, (J i).comap (algebraMap R (S i))
  refine ⟨I, fun j => le_antisymm
    (Ideal.map_le_iff_le_comap.2 (iInf_le (fun i => (J i).comap (algebraMap R (S i))) j))
    fun b hb => ?_⟩
  let f : (R ⧸ I) →ₗ[R] ∀ i, S i ⧸ J i :=
    LinearMap.pi fun i => (Ideal.quotientMapₐ (J i) (Algebra.ofId R (S i))
      (iInf_le (fun i => (J i).comap (algebraMap R (S i))) i)).toLinearMap
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_iInf.2 fun i => Ideal.mem_comap.2 <|
      Ideal.Quotient.eq_zero_iff_mem.1
        (show Ideal.Quotient.mk (J i) (algebraMap R (S i) r) = 0 from congrFun hx i))
  have key : b ⊗ₜ[R] (1 : R ⧸ I) = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := S j) f hf
    apply (TensorProduct.piRight R R (S j) fun i => S i ⧸ J i).injective
    funext i
    simp only [LinearMap.lTensor_tmul, TensorProduct.piRight_apply, map_zero, Pi.zero_apply,
      TensorProduct.piRightHom_tmul]
    have hker : (J i).map (Algebra.TensorProduct.includeRight :
        S i →ₐ[R] S j ⊗[R] S i).toRingHom ≤ RingHom.ker (Algebra.TensorProduct.map
          (AlgHom.id R (S j)) (Ideal.Quotient.mkₐ R (J i))) := by
      refine Ideal.map_le_iff_le_comap.2 fun c hc => ?_
      change Algebra.TensorProduct.map (AlgHom.id R (S j)) (Ideal.Quotient.mkₐ R (J i))
        ((1 : S j) ⊗ₜ[R] c) = 0
      rw [Algebra.TensorProduct.map_tmul, show Ideal.Quotient.mkₐ R (J i) c = 0 from
        Ideal.Quotient.eq_zero_iff_mem.2 hc, TensorProduct.tmul_zero]
    have := hker (hJ i j (Ideal.mem_map_of_mem _ hb))
    rw [RingHom.mem_ker, Algebra.TensorProduct.includeLeftRingHom_apply,
      Algebra.TensorProduct.map_tmul, map_one] at this
    simpa [f, ← Ideal.Quotient.mkₐ_eq_mk R] using this
  let π := Algebra.TensorProduct.lift (Ideal.Quotient.mkₐ R (I.map (algebraMap R (S j))))
    (Ideal.quotientMapₐ (I.map (algebraMap R (S j))) (Algebra.ofId R (S j)) Ideal.le_comap_map)
    fun _ _ => Commute.all _ _
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [π] using congrArg π key)

variable {k : CommRingCat.{u}}

/-- Base change of a covering member along a map of algebras. -/
private theorem exists_flat_over {X T : CommAlgCat.{u} k} {Y : CommAlgCat.{u} k} (φ : X ⟶ Y)
    (ψ : X ⟶ T) (hφ : φ.hom.toRingHom.Flat) (hfp : φ.hom.toRingHom.FinitePresentation)
    (p : PrimeSpectrum T) (q : PrimeSpectrum Y)
    (h : PrimeSpectrum.comap ψ.hom.toRingHom p = PrimeSpectrum.comap φ.hom.toRingHom q) :
    ∃ (Z : CommAlgCat.{u} k) (χ : T ⟶ Z) (χ' : Y ⟶ Z), ψ ≫ χ = φ ≫ χ' ∧
      χ.hom.toRingHom.Flat ∧ χ.hom.toRingHom.FinitePresentation ∧
      ∃ z, PrimeSpectrum.comap χ.hom.toRingHom z = p := by
  let : Algebra X T := ψ.hom.toRingHom.toAlgebra
  let : Algebra X Y := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k X T := IsScalarTower.of_algebraMap_eq fun c => (ψ.hom.commutes c).symm
  have : IsScalarTower k X Y := IsScalarTower.of_algebraMap_eq fun c => (φ.hom.commutes c).symm
  have : Module.Flat X Y := RingHom.flat_algebraMap_iff.1 hφ
  have : Algebra.FinitePresentation X Y := RingHom.finitePresentation_algebraMap.1 hfp
  obtain ⟨z, hz, -⟩ := exists_prime_tensorProduct p q h
  refine ⟨CommAlgCat.of k ((T : Type u) ⊗[X] (Y : Type u)),
    CommAlgCat.ofHom
      ((IsScalarTower.toAlgHom T T ((T : Type u) ⊗[X] (Y : Type u))).restrictScalars k),
    CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight :
      (Y : Type u) →ₐ[X] (T : Type u) ⊗[X] (Y : Type u)).restrictScalars k), ?_, ?_, ?_, z, hz⟩
  · ext x
    exact ((Algebra.TensorProduct.includeLeft :
        (T : Type u) →ₐ[X] (T : Type u) ⊗[X] (Y : Type u)).commutes x).trans
      ((Algebra.TensorProduct.includeRight :
        (Y : Type u) →ₐ[X] (T : Type u) ⊗[X] (Y : Type u)).commutes x).symm
  · exact RingHom.flat_algebraMap_iff.2
      (inferInstanceAs (Module.Flat T ((T : Type u) ⊗[X] (Y : Type u))))
  · exact RingHom.finitePresentation_algebraMap.2
      (inferInstanceAs (Algebra.FinitePresentation T ((T : Type u) ⊗[X] (Y : Type u))))

/-- An fppf covering sieve contains a finite jointly surjective family of flat maps. -/
theorem exists_finite_flat_family_of_mem {X : (CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X}
    (hS : S ∈ affineFppfTopology k X) :
    ∃ (ι : Type u) (_ : Finite ι) (Y : ι → CommAlgCat.{u} k) (φ : ∀ i, X.unop ⟶ Y i),
      (∀ i, S (φ i).op) ∧ (∀ i, (φ i).hom.toRingHom.Flat) ∧
      ∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p := by
  suffices H : ∀ (T : (CommAlgCat.{u} k)ᵒᵖ) (f : T ⟶ X),
      ∃ (ι : Type u) (_ : Finite ι) (Y : ι → CommAlgCat.{u} k) (φ : ∀ i, T.unop ⟶ Y i),
        (∀ i, S ((φ i).op ≫ f)) ∧ (∀ i, (φ i).hom.toRingHom.Flat) ∧
        ∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p by
    simpa using H X (𝟙 X)
  induction hS with
  | of X R hR =>
    intro T f
    obtain ⟨hsurj, hP⟩ : R.map _ ∈ Scheme.fppfPrecoverage _ := hR
    have key : ∀ p : PrimeSpectrum T.unop, ∃ (Z : CommAlgCat.{u} k) (χ : T.unop ⟶ Z),
        Sieve.generate R (χ.op ≫ f) ∧ χ.hom.toRingHom.Flat ∧
        χ.hom.toRingHom.FinitePresentation ∧
        ∃ z, PrimeSpectrum.comap χ.hom.toRingHom z = p := by
      intro p
      obtain ⟨Z, g, hg, q, hq⟩ := hsurj (PrimeSpectrum.comap f.unop.hom.toRingHom p)
      cases hg with
      | of hg =>
      have hPg := hP hg
      cases hg with
      | @of Y e h =>
        obtain ⟨Z, χ, χ', hcomm, h₁, h₂, h₃⟩ := exists_flat_over e.unop f.unop
          ((HasRingHomProperty.Spec_iff (P := @Flat)).1 hPg.1)
          ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).1 hPg.2) p q hq.symm
        refine ⟨Z, χ, ⟨_, χ'.op, e, h, ?_⟩, h₁, h₂, h₃⟩
        exact Quiver.Hom.unop_inj (by simpa using hcomm.symm)
    choose Z χ hχ hflat hfp hz using key
    have hopen : ∀ p, IsOpen (Set.range (PrimeSpectrum.comap (χ p).hom.toRingHom)) := by
      intro p
      let : Algebra T.unop (Z p) := (χ p).hom.toRingHom.toAlgebra
      have : Module.Flat T.unop (Z p) := RingHom.flat_algebraMap_iff.1 (hflat p)
      have : Algebra.FinitePresentation T.unop (Z p) :=
        RingHom.finitePresentation_algebraMap.1 (hfp p)
      exact (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
        (R := T.unop) (S := Z p)).isOpen_range
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen fun p _ =>
      Set.mem_iUnion.2 ⟨p, hz p⟩
    refine ⟨t, inferInstance, fun i => Z i.1, fun i => χ i.1, fun i => hχ _, fun i => hflat _,
      fun p => ?_⟩
    obtain ⟨p', hp', q, hq⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ p))
    exact ⟨⟨p', hp'⟩, q, hq⟩
  | top X =>
    intro T f
    exact ⟨PUnit, inferInstance, fun _ => T.unop, fun _ => 𝟙 _, fun _ => trivial,
      fun _ => RingHom.Flat.id _, fun p => ⟨⟨⟩, p, rfl⟩⟩
  | pullback X S _ Y g ih =>
    intro T f
    obtain ⟨ι, hι, Z, φ, h₁, h₂, h₃⟩ := ih T (f ≫ g)
    exact ⟨ι, hι, Z, φ, fun i => by simpa using h₁ i, h₂, h₃⟩
  | transitive X S R _ _ ih₁ ih₂ =>
    intro T f
    obtain ⟨ι, hι, Z, φ, h₁, h₂, h₃⟩ := ih₁ T f
    choose κ hκ W ψ g₁ g₂ g₃ using fun i => ih₂ (h₁ i) _ (𝟙 _)
    refine ⟨Σ i, κ i, inferInstance, fun x => W x.1 x.2, fun x => φ x.1 ≫ ψ x.1 x.2,
      fun x => by simpa using g₁ x.1 x.2, fun x => RingHom.Flat.comp (h₂ x.1) (g₂ x.1 x.2),
      fun p => ?_⟩
    obtain ⟨i, q, rfl⟩ := h₃ p
    obtain ⟨j, r, rfl⟩ := g₃ i q
    exact ⟨⟨i, j⟩, r, rfl⟩

end AlgebraicGeometry
