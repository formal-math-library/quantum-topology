import Canon.ClassicalLanglands.FormalDiscAtPoint.Sanity
import Canon.ClassicalLanglands.FormalDiscAtPoint.Witnesses.Completion
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The disc at a point of a curve is the spectrum of a completion

Let `x` be a rational point of a scheme `X` over a field `k` and let `𝒪` be the completed local ring
at `x`.  The disc at `x` is the spectrum of `𝒪`; with parameters in a `k`-algebra `R` it is the
spectrum of the limit of the algebras `𝒪 / 𝔪ⁿ ⊗ R`.  A uniformiser `t` identifies these rings with
`k⟦t⟧` and `R⟦t⟧`, in exactly one way for which the maps from the discs to `X` and to `X × Spec R`
are the canonical ones.

## Main results

* `AlgebraicGeometry.existsUnique_iso_completedStalk`: `Spec k⟦t⟧ → X` is the map from the spectrum
  of the completed local ring.
* `AlgebraicGeometry.existsUnique_iso_completedDisc`: `Spec R⟦t⟧ → X × Spec R` is the map from the
  spectrum of the completed tensor product with `R`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory IsLocalRing
open scoped PowerSeries TensorProduct

/-- An endomorphism of a ring of power series that fixes the constants and the variable is the
identity. -/
theorem PowerSeries.ringHom_apply_eq_self {R : Type*} [CommRing R] (σ : R⟦X⟧ →+* R⟦X⟧)
    (hC : ∀ r, σ (C r) = C r) (hX : σ X = X) (f : R⟦X⟧) : σ f = f := by
  have hp (p : Polynomial R) : σ p = p := by
    have h : σ.comp Polynomial.coeToPowerSeries.ringHom = Polynomial.coeToPowerSeries.ringHom :=
      Polynomial.ringHom_ext (fun r => by simp [hC]) (by simp [hX])
    exact congrArg (fun g : Polynomial R →+* R⟦X⟧ => g p) h
  ext n
  obtain ⟨g, hg⟩ : X ^ (n + 1) ∣ f - (trunc (n + 1) f : R⟦X⟧) := X_pow_dvd_iff.2 fun m hm => by
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, if_pos hm, sub_self]
  have hσ := congrArg σ hg
  rw [map_sub, map_mul, map_pow, hX, hp] at hσ
  have h : X ^ (n + 1) ∣ σ f - f :=
    ⟨σ g - g, by rw [mul_sub, ← hσ, ← hg]; ring⟩
  have := X_pow_dvd_iff.1 h n n.lt_succ_self
  rwa [map_sub, sub_eq_zero] at this

noncomputable section

namespace AlgebraicGeometry

open FormalDiscAtPointTests

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

/-- The local ring at a point of a scheme over `k` is an algebra over `k`. -/
abbrev stalkAlgebra (p : X.left) : Algebra k (X.left.presheaf.stalk p) :=
  (constantsToStalk X p).hom.toAlgebra

attribute [local instance] stalkAlgebra

/-- The completed local ring at a rational point.

See more: zhu-intro-affine-grassmannians p.7 -/
abbrev CompletedStalk : Type u :=
  AdicCompletion (maximalIdeal (X.left.presheaf.stalk (ratPointImage x)))
    (X.left.presheaf.stalk (ratPointImage x))

/-- The map from the local ring at `x` to its completion. -/
abbrev stalkToCompletion : X.left.presheaf.stalk (ratPointImage x) →+* CompletedStalk x :=
  algebraMap _ _

/-- The map to `X` from the spectrum of the completed local ring at `x`. -/
def completedStalkMap :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (CompletedStalk x)))) ⟶ X :=
  Over.homMk (Spec.map (CommRingCat.ofHom (stalkToCompletion x)) ≫
    X.left.fromSpecStalk (ratPointImage x)) (by
      rw [Category.assoc, fromSpecStalk_hom, ← Spec.map_comp]
      rfl)

variable (R : Type u) [CommRing R] [Algebra k R]

/-- The map from the local ring at `x` to the tensor product of its completion with `R`. -/
abbrev stalkToTensor : X.left.presheaf.stalk (ratPointImage x) →+* CompletedStalk x ⊗[k] R :=
  (Algebra.TensorProduct.includeLeftRingHom : CompletedStalk x →+* _).comp (stalkToCompletion x)

/-- The map from `R` to its tensor product with the completed local ring. -/
abbrev parametersToTensor : R →+* CompletedStalk x ⊗[k] R :=
  (Algebra.TensorProduct.includeRight : R →ₐ[k] CompletedStalk x ⊗[k] R).toRingHom

/-- The completed tensor product of the completed local ring `𝒪` at `x` with `R`: the limit of the
algebras `𝒪 / 𝔪ⁿ ⊗ R`, for `𝔪` the maximal ideal.

See more: zhu-intro-affine-grassmannians p.7 -/
abbrev CompletedTensor : Type u :=
  AdicCompletion ((maximalIdeal (X.left.presheaf.stalk (ratPointImage x))).map (stalkToTensor x R))
    (CompletedStalk x ⊗[k] R)

/-- The disc at `x` with parameters in `R`: the spectrum of the completed tensor product.

See more: zhu-intro-affine-grassmannians p.7 -/
abbrev completedDisc : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (CompletedTensor x R))))

/-- The map from the disc at `x` with parameters in `R` to `X × Spec R`, given by the maps to the
completed tensor product from the local ring at `x` and from `R`. -/
def completedDiscMap :
    completedDisc x R ⟶ X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
  lift
    (Over.homMk (Spec.map (CommRingCat.ofHom ((algebraMap _ (CompletedTensor x R)).comp
        (stalkToTensor x R))) ≫ X.left.fromSpecStalk (ratPointImage x)) (by
      rw [Category.assoc, fromSpecStalk_hom, ← Spec.map_comp]
      rfl))
    (Over.homMk (Spec.map (CommRingCat.ofHom ((algebraMap _ (CompletedTensor x R)).comp
        (parametersToTensor x R)))) (by
      change _ ≫ Spec.map _ = _
      rw [← Spec.map_comp]
      refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun c => ?_)
      exact congrArg (algebraMap _ (CompletedTensor x R)) (AlgHom.commutes
        (Algebra.TensorProduct.includeRight : R →ₐ[k] CompletedStalk x ⊗[k] R) c)))

variable {x} {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- The completed local ring is `k⟦t⟧`. -/
theorem exists_equiv_completedStalk :
    ∃ e : CompletedStalk x ≃+* k⟦X⟧, (∀ a, e (algebraMap _ _ a) = ht.expansion a) ∧
      ∀ c, e (algebraMap k _ c) = PowerSeries.C c := by
  have hX : ht.expansion t = PowerSeries.X := ht.expansion_self
  have hC (c : k) : ∃ a, ht.expansion a = PowerSeries.C c :=
    ⟨(constantsToStalk X _).hom c,
      congrArg (fun φ => φ.hom c) ht.constantsToStalk_comp_expansion⟩
  have h₁ (n : ℕ) (a : X.left.presheaf.stalk (ratPointImage x)) :
      PowerSeries.X ^ n ∣ ht.expansion a ↔ t ^ n ∣ a := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨b, rfl⟩ := ih ((pow_dvd_pow _ n.le_succ).trans h)
        rw [map_mul, map_pow, hX, pow_succ] at h
        have hb := (mul_dvd_mul_iff_left (pow_ne_zero n PowerSeries.X_ne_zero)).1 h
        have hm : b ∈ maximalIdeal (X.left.presheaf.stalk (ratPointImage x)) := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          exact ((hu.map ht.expansion).map PowerSeries.constantCoeff).ne_zero
            (PowerSeries.X_dvd_iff.1 hb)
        rw [pow_succ]
        exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 (ht.span_eq.ge hm))
    · have h' := map_dvd ht.expansion h
      rwa [map_pow, hX] at h'
  have h₂ (n : ℕ) (f : k⟦X⟧) : ∃ a, PowerSeries.X ^ n ∣ f - ht.expansion a := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨a, g, hg⟩ := ih
      obtain ⟨b, hb⟩ := hC (PowerSeries.constantCoeff g)
      obtain ⟨g', hg'⟩ : PowerSeries.X ∣ g - PowerSeries.C (PowerSeries.constantCoeff g) :=
        PowerSeries.X_dvd_iff.2 (by simp)
      refine ⟨a + t ^ n * b, g', ?_⟩
      rw [map_add, map_mul, map_pow, hX, hb, ← sub_sub, hg, ← mul_sub, hg']
      ring
  obtain ⟨e, he⟩ := exists_equiv_adicCompletion ht.expansion ht.span_eq h₁ h₂
  exact ⟨e, he, fun c => (he ((constantsToStalk X _).hom c)).trans
    (congrArg (fun φ => φ.hom c) ht.constantsToStalk_comp_expansion)⟩

/-- **The disc at a rational point** is the spectrum of the completed local ring: there is exactly
one isomorphism between `Spec k⟦t⟧` and this spectrum for which the map from the disc to `X` is the
canonical one. -/
theorem existsUnique_iso_completedStalk :
    ∃! e : discOver k k ≅ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (CompletedStalk x)))),
      e.hom ≫ completedStalkMap x = discMap ht := by
  obtain ⟨e, h₁, h₂⟩ := exists_equiv_completedStalk ht
  refine ⟨Over.isoMk (Scheme.Spec.mapIso e.toCommRingCatIso.op) ?_, ?_, fun e' he' => ?_⟩
  · change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext h₂)
  · refine Over.OverMorphism.ext ?_
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map _ ≫ _ = Spec.map _ ≫ _
    rw [← Spec.map_comp_assoc]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f) ≫ _) (RingHom.ext h₁)
  · obtain ⟨f, hf⟩ : ∃ f, e'.hom.left = Spec.map f := ⟨_, (Spec.map_preimage _).symm⟩
    have h₁' : f.hom.comp (stalkToCompletion x) = ht.expansion := by
      have h : Over.Hom.left (e'.hom ≫ completedStalkMap x) = _ := congrArg Over.Hom.left he'
      rw [Over.comp_left, hf] at h
      change Spec.map f ≫ Spec.map _ ≫ _ = Spec.map _ ≫ _ at h
      rw [← Spec.map_comp_assoc, cancel_mono] at h
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    have hσ := PowerSeries.ringHom_apply_eq_self (f.hom.comp e.symm.toRingHom) (fun c => ?_) ?_
    · refine Iso.ext (Over.OverMorphism.ext (hf.trans ?_))
      change Spec.map f = Spec.map (CommRingCat.ofHom e.toRingHom)
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
      simpa using hσ (e a)
    · refine (congrArg f.hom (e.symm_apply_eq.2 (h₂ c).symm)).trans ?_
      exact (congrArg (fun g : _ →+* k⟦X⟧ => g ((constantsToStalk X _).hom c)) h₁').trans
        (congrArg (fun φ => φ.hom c) ht.constantsToStalk_comp_expansion)
    · have hX := ht.expansion_self
      refine (congrArg f.hom (e.symm_apply_eq.2 ((h₁ t).trans hX).symm)).trans (Eq.trans ?_ hX)
      exact congrArg (fun g : _ →+* k⟦X⟧ => g t) h₁'

include ht in
/-- The completed tensor product is the ring of power series over `R`. -/
theorem exists_equiv_completedTensor :
    ∃ e : CompletedTensor x R ≃+* R⟦X⟧,
      (∀ a, e (algebraMap _ _ (stalkToTensor x R a)) =
        PowerSeries.map (algebraMap k R) (ht.expansion a)) ∧
      ∀ r : R, e (algebraMap _ _ (parametersToTensor x R r)) = PowerSeries.C r := by
  obtain ⟨e₀, he₀, hk⟩ := exists_equiv_completedStalk ht
  let φ : CompletedStalk x →ₐ[k] R⟦X⟧ :=
    { (PowerSeries.map (algebraMap k R)).comp e₀.toRingHom with
      commutes' := fun c => by
        refine (congrArg (PowerSeries.map (algebraMap k R)) (hk c)).trans ?_
        simp [PowerSeries.algebraMap_apply] }
  have ht₀ : e₀ (algebraMap _ _ t) = PowerSeries.X := (he₀ t).trans ht.expansion_self
  have hI : (maximalIdeal (X.left.presheaf.stalk (ratPointImage x))).map (stalkToTensor x R) =
      Ideal.span {(algebraMap _ (CompletedStalk x) t ⊗ₜ 1 : CompletedStalk x ⊗[k] R)} := by
    refine (congrArg (Ideal.map (stalkToTensor x R)) ht.span_eq.symm).trans ?_
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  suffices h : ∀ I : Ideal (CompletedStalk x ⊗[k] R), I = Ideal.span {algebraMap _ _ t ⊗ₜ 1} →
      ∃ e : AdicCompletion I (CompletedStalk x ⊗[k] R) ≃+* R⟦X⟧,
        (∀ a, e (algebraMap _ _ (stalkToTensor x R a)) =
          PowerSeries.map (algebraMap k R) (ht.expansion a)) ∧
        ∀ r : R, e (algebraMap _ _ (parametersToTensor x R r)) = PowerSeries.C r from h _ hI
  rintro _ rfl
  have h (a : CompletedStalk x) : ∃ c b, a = algebraMap k _ c + b * algebraMap _ _ t := by
    obtain ⟨b, hb⟩ : PowerSeries.X ∣ e₀ a - PowerSeries.C (PowerSeries.constantCoeff (e₀ a)) :=
      PowerSeries.X_dvd_iff.2 (by simp)
    refine ⟨PowerSeries.constantCoeff (e₀ a), e₀.symm b, e₀.injective ?_⟩
    rw [map_add, map_mul, hk, ht₀, e₀.apply_symm_apply, mul_comm, ← hb]
    ring
  obtain ⟨e, h₁, h₂⟩ := exists_equiv_adicCompletion_tensor (R := R) h φ
    ((congrArg _ ht₀).trans (PowerSeries.map_X _))
  exact ⟨e, fun a => (h₁ _).trans (congrArg (PowerSeries.map (algebraMap k R)) (he₀ a)), h₂⟩

/-- **The family of discs at a rational point** is the spectrum of the completed tensor product:
there is exactly one isomorphism between `Spec R⟦t⟧` and this spectrum for which the map from the
family to `X × Spec R` is the canonical one. -/
theorem existsUnique_iso_completedDisc :
    ∃! e : discOver k R ≅ completedDisc x R, e.hom ≫ completedDiscMap x R = discMapOver ht R := by
  obtain ⟨e, h₁, h₂⟩ := exists_equiv_completedTensor R ht
  have hk : e.toRingHom.comp (algebraMap k (CompletedTensor x R)) = algebraMap k R⟦X⟧ := by
    ext1 c
    refine (congrArg (fun a => e (algebraMap _ _ a)) (AlgHom.commutes
      (Algebra.TensorProduct.includeRight : R →ₐ[k] CompletedStalk x ⊗[k] R) c).symm).trans ?_
    exact (h₂ _).trans (by simp [PowerSeries.algebraMap_apply])
  refine ⟨Over.isoMk (Scheme.Spec.mapIso e.toCommRingCatIso.op) ?_, ?_, fun e' he' => ?_⟩
  · change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hk]
  · refine CartesianMonoidalCategory.hom_ext _ _ (Over.OverMorphism.ext ?_)
      (Over.OverMorphism.ext ?_)
    · rw [discMapOver_fst, Category.assoc, completedDiscMap, lift_fst]
      change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map _ ≫ _ = Spec.map _ ≫ Spec.map _ ≫ _
      rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f) ≫ _) (RingHom.ext h₁)
    · rw [discMapOver_snd, Category.assoc, completedDiscMap, lift_snd]
      change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext h₂)
  · obtain ⟨f, hf⟩ : ∃ f, e'.hom.left = Spec.map f := ⟨_, (Spec.map_preimage _).symm⟩
    have h₁' : f.hom.comp ((algebraMap _ (CompletedTensor x R)).comp (stalkToTensor x R)) =
        (PowerSeries.map (algebraMap k R)).comp ht.expansion := by
      have h := congrArg (fun g => Over.Hom.left (g ≫ fst _ _)) he'
      rw [discMapOver_fst, Category.assoc, completedDiscMap, lift_fst, Over.comp_left, hf] at h
      change Spec.map f ≫ Spec.map _ ≫ _ = Spec.map _ ≫ Spec.map _ ≫ _ at h
      rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, cancel_mono] at h
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    have h₂' : f.hom.comp ((algebraMap _ (CompletedTensor x R)).comp (parametersToTensor x R)) =
        PowerSeries.C := by
      have h := congrArg (fun g => Over.Hom.left (g ≫ snd _ _)) he'
      rw [discMapOver_snd, Category.assoc, completedDiscMap, lift_snd, Over.comp_left, hf] at h
      change Spec.map f ≫ Spec.map _ = Spec.map _ at h
      rw [← Spec.map_comp] at h
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    have hσ := PowerSeries.ringHom_apply_eq_self (f.hom.comp e.symm.toRingHom) (fun r => ?_) ?_
    · refine Iso.ext (Over.OverMorphism.ext (hf.trans ?_))
      change Spec.map f = Spec.map (CommRingCat.ofHom e.toRingHom)
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
      simpa using hσ (e a)
    · refine (congrArg f.hom (e.symm_apply_eq.2 (h₂ r).symm)).trans ?_
      exact congrArg (fun g : R →+* R⟦X⟧ => g r) h₂'
    · have hX : PowerSeries.map (algebraMap k R) (ht.expansion t) = PowerSeries.X := by
        rw [ht.expansion_self, PowerSeries.map_X]
      refine (congrArg f.hom (e.symm_apply_eq.2 ((h₁ t).trans hX).symm)).trans (Eq.trans ?_ hX)
      exact congrArg (fun g : X.left.presheaf.stalk (ratPointImage x) →+* R⟦X⟧ => g t) h₁'

end AlgebraicGeometry
