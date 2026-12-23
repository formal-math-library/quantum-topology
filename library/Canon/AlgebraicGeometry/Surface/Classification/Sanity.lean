import Canon.AlgebraicGeometry.Surface.Classification
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalStructure

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits MonoidalCategory Order

namespace ClassificationSanity

variable {k : Type u} [Field k]

/-- The point `Spec k` has dimension `0`. -/
theorem topologicalKrullDim_spec_field : topologicalKrullDim (Spec (.of k)) = 0 := by
  change topologicalKrullDim (PrimeSpectrum k) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]

/-- `0 ≠ 2` in `WithBot ℕ∞`. -/
theorem zero_ne_two_withBotENat : (0 : WithBot ℕ∞) ≠ 2 := by
  norm_num

/-- `¬ 2 ≤ 1` in `WithBot ℕ∞`. -/
theorem not_two_le_one_withBotENat : ¬ (2 : WithBot ℕ∞) ≤ 1 := by
  intro h
  have h' : (2 : ℕ) ≤ 1 := by exact_mod_cast h
  omega

/-- `x < 2 → x ≤ 1` in `WithBot ℕ∞`. -/
theorem le_one_of_lt_two_withBotENat {x : WithBot ℕ∞} (h : x < 2) : x ≤ 1 := by
  have h' : x < ((1 : ℕ) : WithBot ℕ∞) + 1 := by simpa [one_add_one_eq_two] using h
  simpa using (ENat.WithBot.lt_add_one_iff (n := x) (m := 1)).1 h'

/-- `ord 1 = 0` at every point. -/
theorem ord_one_eq_zero {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (x : X) :
    Scheme.ord (1 : X.functionField) x = 0 := by
  by_cases hx : coheight x = 1
  · rw [Scheme.ord_eq_iff hx one_ne_zero, map_one]
    simp
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hx 1

/-- The empty scheme has dimension `⊥`. -/
theorem topologicalKrullDim_of_isEmpty (X : Scheme.{u}) [IsEmpty X] :
    topologicalKrullDim X = ⊥ := by
  have : IsEmpty (TopologicalSpace.IrreducibleCloseds X) :=
    ⟨fun s ↦ by obtain ⟨x, -⟩ := s.isIrreducible.nonempty; exact isEmptyElim x⟩
  exact Order.krullDim_eq_bot

/-- `⊥ ≠ 2` in `WithBot ℕ∞`. -/
theorem bot_ne_two_withBotENat : (⊥ : WithBot ℕ∞) ≠ 2 := by
  decide

/-- An étale morphism is locally quasi-finite (`Algebra.Etale` gives `Algebra.QuasiFinite` on
affine opens). -/
theorem locallyQuasiFinite_of_etale {P Y : Scheme.{u}} (π : P ⟶ Y) [Etale π] :
    LocallyQuasiFinite π := by
  have h := ‹Etale π›
  rw [HasRingHomProperty.eq_affineLocally @Etale] at h
  rw [HasRingHomProperty.eq_affineLocally @LocallyQuasiFinite]
  refine affineLocally_le (fun {R S} _ _ {g} hg ↦ ?_) π h
  let := g.toAlgebra
  have : Algebra.Etale R S := hg
  exact (inferInstance : Algebra.QuasiFinite R S)

/-- A scheme étale over a field has dimension `≤ 0` (it is locally Artinian, hence discrete). -/
theorem topologicalKrullDim_le_zero_of_etale {P : Scheme.{u}} (π : P ⟶ Spec (.of k))
    [Etale π] : topologicalKrullDim P ≤ 0 := by
  have := locallyQuasiFinite_of_etale π
  have : IsLocallyArtinian P := .of_locallyQuasiFinite π
  exact topologicalKrullDim_zero_of_discreteTopology P

/-- The zero divisor is nef: `C.0 = 0` through `ψ = 1` and local equations `1`. -/
theorem isNef_zero {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (g : X ⟶ Spec (.of k)) : Scheme.IsNef g 0 := by
  intro Z _ _ _ _
  refine ⟨0, le_rfl, 1, fun _ ↦ 1, one_ne_zero, fun c ↦ ⟨isUnit_one, fun x _ ↦ ?_⟩, ?_⟩
  · simp [ord_one_eq_zero]
  · symm
    refine finsum_eq_zero_of_forall_eq_zero fun c ↦ ?_
    rw [map_one]
    erw [ord_one_eq_zero, zero_mul]

/-- Characterisation: the class of a numerically trivial divisor in `Num X` is zero. -/
theorem numericalClass_eq_zero_of_isNumericallyTrivial {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) (D : X.divisors)
    (hD : Scheme.IsNumericallyTrivial f D) :
    (QuotientAddGroup.mk D : NumericalDivisorClassGroup f) = 0 :=
  (QuotientAddGroup.eq_zero_iff D).2 (AddSubgroup.subset_closure hD)

/-- Degenerate: the point `Spec k` has no divisor, so `Num = 0` and `ρ(Spec k) = 0 = rank ℤ⁰`. -/
theorem picardNumber_spec_field :
    picardNumber (𝟙 (Spec (.of k))) = Module.finrank ℤ (Fin 0 → ℤ) := by
  rw [Module.finrank_fin_fun]
  have hdiv : ∀ D : (Spec (.of k)).divisors, D = 0 := by
    rintro ⟨D, hD⟩
    apply Subtype.ext
    ext x
    by_contra hx
    have h1 := hD x hx
    rw [coheight_eq_zero.2 fun y _ ↦ (Subsingleton.elim y x).le] at h1
    exact zero_ne_one h1
  have : Subsingleton (NumericalDivisorClassGroup (𝟙 (Spec (.of k)))) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [hdiv a, hdiv b]
  exact Module.finrank_zero_of_subsingleton

/-- Degenerate: if `X` has no one-dimensional integral closed subscheme proper over `k`, every
divisor is numerically trivial (the curve test is vacuous), so `Num X = 0`. -/
theorem subsingleton_numericalDivisorClassGroup_of_forall_not_isProper {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k))
    (h : ∀ (Z : X.IdealSheafData) [IsIntegral Z.subscheme] [IsLocallyNoetherian Z.subscheme],
      topologicalKrullDim Z.subscheme = 1 → ¬ IsProper (Z.subschemeι ≫ f)) :
    Subsingleton (NumericalDivisorClassGroup f) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [QuotientAddGroup.eq]
  exact AddSubgroup.subset_closure fun Z _ _ h1 hp ↦ (h Z h1 hp).elim

/-- Degenerate: if `X` has no one-dimensional integral closed subscheme proper over `k` (an affine
curve, say), then `ρ(X) = 0`, whatever its divisors. -/
theorem picardNumber_eq_zero_of_forall_not_isProper {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k))
    (h : ∀ (Z : X.IdealSheafData) [IsIntegral Z.subscheme] [IsLocallyNoetherian Z.subscheme],
      topologicalKrullDim Z.subscheme = 1 → ¬ IsProper (Z.subschemeι ≫ f)) :
    picardNumber f = 0 := by
  have := subsingleton_numericalDivisorClassGroup_of_forall_not_isProper f h
  exact Module.finrank_zero_of_subsingleton

/-- Non-instance: the one-point abelian variety `Spec k` (the trivial group, dimension `0`) is
not an abelian surface. -/
theorem not_isAbelianSurface_unit : ¬ IsAbelianSurface (𝟙_ (Over (Spec (.of k)))) := by
  rintro ⟨-, h2⟩
  change topologicalKrullDim (Spec (.of k)) = 2 at h2
  rw [topologicalKrullDim_spec_field] at h2
  exact zero_ne_two_withBotENat h2

/-- Characterisation: an abelian surface is complete (its structure map is proper). -/
theorem isProper_of_isAbelianSurface {A : Over (Spec (.of k))} [GrpObj A]
    (h : IsAbelianSurface A) : IsProper A.hom :=
  h.1.toIsProper

/-- Non-instance: the point `Spec k` is not a K3 surface (it is not a surface). -/
theorem not_isK3Surface_spec_field : ¬ IsK3Surface (𝟙 (Spec (.of k))) := by
  rintro ⟨-, h2, -⟩
  rw [topologicalKrullDim_spec_field] at h2
  exact zero_ne_two_withBotENat h2

/-- Characterisation: over an algebraically closed field a K3 surface is a minimal model (its
canonical divisor `K = 0` is nef). -/
theorem isMinimalModel_of_isK3Surface [IsAlgClosed k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    (h : IsK3Surface f) : IsMinimalModel f := by
  obtain ⟨hn, -, -, hi, hl, hK⟩ := h
  exact ⟨hn, hi, hl, 0, hK, isNef_zero f⟩

/-- Characterisation: over an algebraically closed field an Enriques surface has an étale double
cover (a `ℤ/2`-torsor) which is a minimal model. -/
theorem exists_cover_isMinimalModel_of_isEnriquesSurface [IsAlgClosed k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} (h : IsEnriquesSurface f) :
    ∃ (P : Scheme.{u}) (π : P ⟶ X) (σ : P ⟶ P), π.IsZModTwoTorsor σ ∧ IsMinimalModel (π ≫ f) := by
  obtain ⟨P, π, σ, hπ, hP⟩ := h
  exact ⟨P, π, σ, hπ, isMinimalModel_of_isK3Surface hP⟩

/-- Non-instance: the empty scheme is not an Enriques surface (its cover `P` would be empty, of
dimension `⊥ ≠ 2`). -/
theorem not_isEnriquesSurface_of_isEmpty {X : Scheme.{u}} [IsEmpty X] (f : X ⟶ Spec (.of k)) :
    ¬ IsEnriquesSurface f := by
  rintro ⟨P, π, -, -, -, h2, -⟩
  have : IsEmpty P := ⟨fun p ↦ isEmptyElim (π.base p)⟩
  rw [topologicalKrullDim_of_isEmpty P] at h2
  exact bot_ne_two_withBotENat h2

/-- Non-instance: the point `Spec k` is not an Enriques surface (its cover `P` would be étale over
`k`, of dimension `≤ 0`, not `2`). -/
theorem not_isEnriquesSurface_spec_field : ¬ IsEnriquesSurface (𝟙 (Spec (.of k))) := by
  rintro ⟨P, π, -, ⟨-, -, _, -, -⟩, -, h2, -⟩
  have := topologicalKrullDim_le_zero_of_etale π
  rw [h2] at this
  exact not_two_le_one_withBotENat (this.trans zero_le_one)

/-- Characterisation: the quotient of a K3 surface by a free involution (a `ℤ/2`-torsor) is an
Enriques surface, in every characteristic. -/
theorem isEnriquesSurface_of_isZModTwoTorsor {X P : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {π : P ⟶ X} {σ : P ⟶ P} (hπ : π.IsZModTwoTorsor σ) (hP : IsK3Surface (π ≫ f)) :
    IsEnriquesSurface f :=
  ⟨P, π, σ, hπ, hP⟩

/-- Non-instance: the point `Spec k`, of general type (`κ = 0 = dim`), is not a surface of general
type. -/
theorem not_isSurfaceOfGeneralType_spec_field :
    ¬ IsSurfaceOfGeneralType (𝟙 (Spec (.of k))) := by
  rintro ⟨h2, -⟩
  rw [topologicalKrullDim_spec_field] at h2
  exact zero_ne_two_withBotENat h2

/-- Agreement: a surface of general type is of general type in the sense of Definition 9.1.4
(some nice birational model has `κ = dim X`). -/
theorem isGeneralType_of_isSurfaceOfGeneralType {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    (h : IsSurfaceOfGeneralType f) : IsGeneralType f := by
  obtain ⟨hX, hκ⟩ := h
  by_contra hne
  have hle : birationalKodairaDimension f ≤ 1 := by
    unfold birationalKodairaDimension
    refine iSup_le fun Y ↦ iSup_le fun g ↦ iSup_le fun hn ↦ iSup_le fun hi ↦ iSup_le fun hl ↦
      iSup_le fun hb ↦ ?_
    have h1 : kodairaDimension g ≤ birationalKodairaDimension f := by
      unfold birationalKodairaDimension
      exact le_iSup_of_le Y (le_iSup_of_le g (le_iSup_of_le hn (le_iSup_of_le hi
        (le_iSup_of_le hl (le_iSup_of_le hb le_rfl)))))
    have h2 : kodairaDimension g ≠ 2 := fun heq ↦ hne ⟨Y, g, hi, hl, hn, hb, heq.trans hX.symm⟩
    exact le_one_of_lt_two_withBotENat (lt_of_le_of_ne (hκ ▸ h1) h2)
  rw [hκ] at hle
  exact not_two_le_one_withBotENat hle

end ClassificationSanity

end AlgebraicGeometry

