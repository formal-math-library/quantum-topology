import Canon.AlgebraicGeometry.Surface.Basic.Sanity
import Canon.AlgebraicGeometry.Surface.Minimal
import Canon.Lemmas.ComplementaryLemmas.MinimalSurface.Extension
import Canon.Lemmas.ComplementaryLemmas.MinimalSurface.FiniteBirational
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits Order MonoidalCategory CartesianMonoidalCategory Scheme MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MinimalSanity

open ComplementaryLemmas.MinimalSurface

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- `Spec k` is nonempty. -/
theorem nonempty_spec_field : Nonempty (Spec (.of k)) :=
  inferInstanceAs (Nonempty (PrimeSpectrum k))

/-- The one-point space `Spec k` has Krull dimension `0`. -/
theorem topologicalKrullDim_spec_field : topologicalKrullDim (Spec (.of k)) = 0 := by
  change topologicalKrullDim (PrimeSpectrum k) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k)]

/-- No point of `Spec k` has codimension one. -/
theorem coheight_spec_field_ne_one (x : Spec (.of k)) : coheight x ≠ 1 := by
  have : coheight x = 0 := coheight_eq_zero.mpr fun y _ ↦ (Subsingleton.elim y x).le
  rw [this]
  exact zero_ne_one

/-- `Spec k → Spec k` is geometrically integral: every base change is `Spec K`. -/
theorem geometricallyIntegral_id_spec_field : GeometricallyIntegral (𝟙 (Spec (.of k))) := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  have : IsIso snd := h.isIso_snd_of_isIso
  obtain ⟨p⟩ := nonempty_spec_field (k := K)
  have : Nonempty Z := ⟨inv snd p⟩
  exact isIntegral_of_isOpenImmersion snd

/-- `k → Γ(Spec k) → k(Spec k)` is surjective. -/
theorem surjective_algebraMap_functionField_spec_field :
    letI : Nonempty (⊤ : (Spec (.of k)).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
    letI : Algebra k (Spec (.of k)).functionField :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appTop (𝟙 (Spec (.of k))) ≫
        (Spec (.of k)).germToFunctionField ⊤).hom.toAlgebra
    Function.Surjective (algebraMap k (Spec (.of k)).functionField) := by
  let _ : Nonempty (⊤ : (Spec (.of k)).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  have hfr := functionField_isFractionRing_of_isAffineOpen (Spec (.of k)) ⊤ (isAffineOpen_top _)
  have hfield : IsField Γ(Spec (.of k), ⊤) := MulEquiv.isField (Field.toIsField k)
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv
  have h1 := (IsFractionRing.surjective_iff_isField (R := Γ(Spec (.of k), ⊤))
    (K := (Spec (.of k)).functionField)).mpr hfield
  have h2 : Function.Surjective
      ((Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appTop (𝟙 (Spec (.of k)))).hom := by
    rw [Scheme.Hom.id_appTop, Category.comp_id]
    exact (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective
  rw [RingHom.algebraMap_toAlgebra, ← Category.assoc, CommRingCat.hom_comp, RingHom.coe_comp]
  exact h1.comp h2

/-- If `algebraMap K L` is surjective, every subalgebra of `L` has transcendence degree `0`. -/
theorem trdeg_adjoin_eq_zero_of_surjective {K L : Type u} [Field K] [CommRing L] {_ : Algebra K L}
    (h : Function.Surjective (algebraMap K L)) (S : Set L) :
    Algebra.trdeg K (Algebra.adjoin K S) = 0 := by
  have : Algebra.IsAlgebraic K L :=
    ⟨fun z ↦ by obtain ⟨c, rfl⟩ := h z; exact isAlgebraic_algebraMap c⟩
  exact le_antisymm ((trdeg_le_of_injective (Algebra.adjoin K S).val
    fun _ _ h ↦ Subtype.ext h).trans (trdeg_eq_zero (R := K) (A := L)).le) (by simp only [zero_le])

/-- `ord_x 1 = 0`. -/
theorem ord_one_eq_zero [IsIntegral X] [IsLocallyNoetherian X] (x : X) :
    Scheme.ord (1 : X.functionField) x = 0 := by
  have h := Scheme.ord_mul (x := x) (one_ne_zero (α := X.functionField)) one_ne_zero
  rw [one_mul] at h
  omega

/-- A scheme finite over a field has dimension `≤ 0` (its ring of global sections is a finite
algebra over the field, hence Artinian). -/
theorem topologicalKrullDim_le_zero_of_isFinite {K : Type u} [Field K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) [IsFinite g] : topologicalKrullDim Y ≤ 0 := by
  have : IsAffine Y := isAffine_of_isAffineHom g
  have hfin : ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop).hom.Finite :=
    RingHom.Finite.comp g.finite_appTop (RingHom.Finite.of_surjective _
      (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective)
  let _ : Algebra K Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop).hom.toAlgebra
  have : Module.Finite K Γ(Y, ⊤) := hfin
  have : IsArtinianRing Γ(Y, ⊤) := IsArtinianRing.of_finite K Γ(Y, ⊤)
  rw [IsHomeomorph.topologicalKrullDim_eq _ Y.isoSpec.hom.homeomorph.isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum Γ(Y, ⊤)) ≤ 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact_mod_cast Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 Γ(Y, ⊤))

/-- The point `Spec k` (dimension `0`) is not a regular surface. -/
theorem not_isRegularSurface_spec_field : ¬ (Spec (.of k)).IsRegularSurface := by
  intro h
  have h2 := h.topologicalKrullDim_eq_two
  rw [topologicalKrullDim_spec_field] at h2
  exact absurd h2 (by decide)

/-- The zero divisor meets every integral closed subscheme with intersection number `0`. -/
theorem isIntersectionNumber_zero [IsIntegral X] [IsLocallyNoetherian X] (I : X.IdealSheafData)
    [IsIntegral I.subscheme] [IsLocallyNoetherian I.subscheme] (f : I.subscheme ⟶ Spec (.of k)) :
    I.IsIntersectionNumber f 0 0 := by
  refine ⟨1, fun _ ↦ 1, one_ne_zero, fun c ↦ ⟨isUnit_one, fun x _ ↦ ?_⟩, ?_⟩
  · simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, map_one, mul_one,
      ord_one_eq_zero]
  · simp only [map_one, ord_one_eq_zero, zero_mul, finsum_zero]

/-- A morphism `g` inverting `f` over a dense open `V` with dense preimage is a two-sided inverse
of `f`, for reduced separated `X`, `Y` (both composites agree with `𝟙` on a dense open). -/
theorem isIso_of_comp_eq_inv_restrict {X Y : Scheme.{u}} [IsReduced X] [IsReduced Y]
    [X.IsSeparated] [Y.IsSeparated] (f : X ⟶ Y) (g : Y ⟶ X) (V : Y.Opens)
    (hV : Dense (V : Set Y)) (hfV : Dense ((f ⁻¹ᵁ V : X.Opens) : Set X)) [IsIso (f ∣_ V)]
    (hg : V.ι ≫ g = inv (f ∣_ V) ≫ (f ⁻¹ᵁ V).ι) : IsIso f := by
  have : IsDominant V.ι := Opens.isDominant_ι hV
  have : IsDominant (f ⁻¹ᵁ V).ι := Opens.isDominant_ι hfV
  refine ⟨g, ?_, ?_⟩
  · refine ext_of_isDominant_of_isSeparated (terminal.from X) (terminal.hom_ext _ _)
      (f ⁻¹ᵁ V).ι ?_
    rw [Category.comp_id, ← Category.assoc, ← morphismRestrict_ι, Category.assoc, hg,
      IsIso.hom_inv_id_assoc]
  · refine ext_of_isDominant_of_isSeparated (terminal.from Y) (terminal.hom_ext _ _) V.ι ?_
    rw [Category.comp_id, ← Category.assoc, hg, Category.assoc, ← morphismRestrict_ι,
      IsIso.inv_hom_id_assoc]

/-- `Proj R[x_σ] ⟶ Spec R` has a section: the point `[1 : ⋯ : 1]` on the chart
`D₊(x_i) = Spec R[x_σ]_{(x_i)}`. -/
theorem exists_section_proj (R : CommRingCat.{u}) {σ : Type} (i : σ) :
    ∃ p : Spec R ⟶ Proj (homogeneousSubmodule σ R),
      p ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) = 𝟙 _ := by
  have hx : (X i : MvPolynomial σ R) ∈ homogeneousSubmodule σ R 1 :=
    (mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X R i)
  have hu : IsUnit (eval (fun _ ↦ (1 : R)) (X i : MvPolynomial σ R)) := by
    simp only [eval_X, isUnit_one]
  let φ : HomogeneousLocalization.Away (homogeneousSubmodule σ R) (X i) →+* R :=
    (IsLocalization.Away.lift (X i : MvPolynomial σ R)
      (S := Localization.Away (X i : MvPolynomial σ R)) hu).comp (algebraMap _ _)
  refine ⟨Spec.map (CommRingCat.ofHom φ) ≫ Proj.awayι _ _ hx one_pos, ?_⟩
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_id]
  congr 1
  ext r
  change IsLocalization.Away.lift (X i : MvPolynomial σ R)
      (S := Localization.Away (X i : MvPolynomial σ R)) hu
      (Localization.mk (algebraMap R (homogeneousSubmodule σ R 0) r : MvPolynomial σ R) 1) = r
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift, IsLocalization.lift_eq]
  simp only [SetLike.GradeZero.coe_algebraMap, algebraMap_eq, eval_C]

/-- The point `Spec k ⟶ Spec k` is nice: smooth, geometrically integral, and projective through
the closed immersion `Spec k ≅ ℙ⁰_k` of the point `[1]`. -/
theorem isNice_id_spec_field : Scheme.Hom.IsNice (𝟙 (Spec (.of k))) := by
  have := geometricallyIntegral_id_spec_field (k := k)
  have : IsVariety (𝟙 (Spec (.of k))) := { }
  obtain ⟨p, hp⟩ := exists_section_proj (.of k) (0 : Fin (0 + 1))
  have : IsClosedImmersion (p ≫ Proj.toSpecZero _ ≫
      Spec.map (CommRingCat.ofHom (algebraMap k _))) := by
    rw [hp]
    infer_instance
  have : IsClosedImmersion p := .of_comp _ (Proj.toSpecZero _ ≫
      Spec.map (CommRingCat.ofHom (algebraMap k _)))
  have : Scheme.Hom.IsProjectiveVariety (𝟙 (Spec (.of k))) := ⟨0, p, this, hp⟩
  exact { }

/-- Non-instance: the point `Spec k` is not relatively minimal (it is not a regular surface; every
proper birational morphism out of it is vacuously an isomorphism). -/
theorem not_isRelativelyMinimal_spec_field : ¬ (Spec (.of k)).IsRelativelyMinimal :=
  fun h ↦ not_isRegularSurface_spec_field h.1

/-- Non-instance: the point `Spec k` is not minimal over itself (it is not a regular surface). -/
theorem not_isMinimal_spec_field : ¬ Scheme.IsMinimal (𝟙 (Spec (.of k))) :=
  fun h ↦ not_isRelativelyMinimal_spec_field h.1

/-- Non-instance: the point is not relatively minimal over itself. -/
theorem not_isRelativelyMinimalOver_id_spec_field :
    ¬ Scheme.IsRelativelyMinimalOver (𝟙 (Spec (.of k))) :=
  fun h ↦ not_isRegularSurface_spec_field h.1

/-- Non-instance: the point is not minimal over itself. -/
theorem not_isMinimalOver_id_spec_field : ¬ Scheme.IsMinimalOver (𝟙 (Spec (.of k))) :=
  fun h ↦ not_isRelativelyMinimalOver_id_spec_field h.1

/-- Agreement: a relatively minimal surface with a proper `X → S` is relatively minimal over `S`
(the fibered notion quantifies over fewer morphisms). -/
theorem IsRelativelyMinimal.isRelativelyMinimalOver {S : Scheme.{u}} (s : X ⟶ S)
    (h : X.IsRelativelyMinimal) (hs : IsProper s) : Scheme.IsRelativelyMinimalOver s :=
  ⟨h.1, hs, fun Y _ f _ hY _ hf hb ↦ h.2 Y f hY hf hb⟩

/-- Characterisation (Definition 9.3.5): for a regular surface `X`, the birational-map clause of
`IsMinimal` implies `IsRelativelyMinimal`: a proper birational `f : X ⟶ Y`, an isomorphism over a
dense `V`, is inverted by the morphism `g` extending the partial isomorphism
`(f ∣_ V)⁻¹ : Y ⇢ X`. -/
theorem isRelativelyMinimal_of_forall_partialIso (hX : X.IsRegularSurface)
    (h : ∀ (Y : Scheme.{u}) (e : Y.PartialIso X), Y.IsRegularSurface →
      ∃ g : Y ⟶ X, g.toRationalMap = e.toRationalMap) :
    X.IsRelativelyMinimal := by
  refine ⟨hX, fun Y f hY _ ⟨V, hV, hfV, _⟩ ↦ ?_⟩
  obtain ⟨g, hg⟩ := h Y ⟨V, hV, f ⁻¹ᵁ V, hfV, (asIso (f ∣_ V)).symm⟩ hY
  exact isIso_of_comp_eq_inv_restrict f g V hV hfV (comp_eq_of_toRationalMap_eq _ g hg)

/-- Characterisation (§9.3.1.6, fibered Definition 9.3.5): for a regular surface `X` with `s`
proper, the `S`-birational-map clause of `IsMinimalOver s` implies `IsRelativelyMinimalOver s`
(the inverse partial isomorphism `(f ∣_ V)⁻¹` is over `S` because `f` is). -/
theorem isRelativelyMinimalOver_of_forall_partialIso {S : Scheme.{u}} (s : X ⟶ S)
    (hX : X.IsRegularSurface) (hs : IsProper s)
    (h : ∀ (Y : Scheme.{u}) (t : Y ⟶ S) (e : Y.PartialIso X), e.IsOver t s →
      Y.IsRegularSurface → IsProper t →
        ∃ g : Y ⟶ X, g ≫ s = t ∧ g.toRationalMap = e.toRationalMap) :
    Scheme.IsRelativelyMinimalOver s := by
  refine ⟨hX, hs, fun Y t f hft hY ht _ ⟨V, hV, hfV, _⟩ ↦ ?_⟩
  obtain ⟨g, -, hg⟩ := h Y t ⟨V, hV, f ⁻¹ᵁ V, hfV, (asIso (f ∣_ V)).symm⟩ (by
    simp only [PartialIso.IsOver, Iso.symm_hom, asIso_inv, ← hft]
    rw [← Category.assoc (f ⁻¹ᵁ V).ι, ← morphismRestrict_ι, Category.assoc,
      IsIso.inv_hom_id_assoc]) hY ht
  exact isIso_of_comp_eq_inv_restrict f g V hV hfV (comp_eq_of_toRationalMap_eq _ g hg)

/-- The canonical divisors of the point `Spec k` are exactly `K = 0` (`ω = 1 ∈ ⋀⁰`, and a
divisor is supported in codimension one, where the point has nothing). -/
theorem isCanonicalDivisor_spec_field_iff (K : AlgebraicCycle (Spec (.of k)) ℤ) :
    IsCanonicalDivisor (𝟙 (Spec (.of k))) K ↔ K = 0 := by
  constructor
  · rintro ⟨hK, -⟩
    ext x
    by_contra h
    exact coheight_spec_field_ne_one x (hK x (by
      simpa only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply] using h))
  · rintro rfl
    unfold IsCanonicalDivisor
    try dsimp only
    refine ⟨zero_mem _, 0, exteriorPower.ιMulti _ 0 ![], ?_, ?_,
      fun x hx ↦ absurd hx (coheight_spec_field_ne_one x)⟩
    · rw [topologicalKrullDim_spec_field]; rfl
    · intro h
      have := congrArg Subtype.val h
      rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply] at this
      simp only [ZeroMemClass.coe_zero, one_ne_zero] at this

/-- The point has Kodaira dimension `0`: `ω = 𝒪`, `H⁰(ω^{⊗m}) = k ≠ 0` and `φ_m` maps to a
point (counting sections, `h⁰ = 1`, would give `1`; the empty fallback gives `⊥`). -/
theorem kodairaDimension_spec_field : kodairaDimension (𝟙 (Spec (.of k))) = 0 := by
  have hsurj := surjective_algebraMap_functionField_spec_field (k := k)
  try dsimp only at hsurj
  unfold kodairaDimension
  try dsimp only
  apply le_antisymm
  · refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun m ↦ iSup_le fun _ ↦ iSup_le fun g₀ ↦
      iSup_le fun _ ↦ ?_
    rw [trdeg_adjoin_eq_zero_of_surjective hsurj]
    simp only [map_zero, WithBot.coe_zero, Std.le_refl]
  · refine le_iSup_of_le 0 <| le_iSup_of_le ((isCanonicalDivisor_spec_field_iff 0).mpr rfl) <|
      le_iSup_of_le 1 <| le_iSup_of_le one_pos <| le_iSup_of_le 1 <|
      le_iSup_of_le ⟨one_ne_zero, fun x ↦ by simp only [ord_one_eq_zero, Nat.cast_one,
        Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, mul_zero, add_zero, Std.le_refl]⟩ ?_
    simp only [ne_eq, Int.cast_ofNat_Int, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
      Int.reduceMul, WithBot.coe_nonneg, zero_le]

/-- Agreement (Definition 9.1.3 on a nice `X`): a nice `X` is a nice model of itself, so
`κ(X) ≤ κ_bir(X)` (equality is the independence of the model, Proposition 9.1.2(a)). -/
theorem kodairaDimension_le_birationalKodairaDimension [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) (hf : f.IsNice) :
    kodairaDimension f ≤ birationalKodairaDimension f :=
  le_iSup_of_le X <| le_iSup_of_le f <| le_iSup_of_le hf <| le_iSup_of_le ‹_› <|
    le_iSup_of_le ‹_› <| le_iSup_of_le (BirationalOver.refl f) le_rfl

/-- Degenerate: the empty scheme has no nice birational model (a nice `Y` is nonempty and a dense
open of it would be empty), so its `κ_bir` is `⊥`. -/
theorem birationalKodairaDimension_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) :
    birationalKodairaDimension f = ⊥ := by
  rw [eq_bot_iff]
  unfold birationalKodairaDimension
  refine iSup_le fun Y ↦ iSup_le fun g ↦ iSup_le fun _ ↦ iSup_le fun hY ↦ iSup_le fun _ ↦
    iSup_le fun hB ↦ ?_
  obtain ⟨e, -⟩ := hB
  obtain ⟨y, hy⟩ := e.dense_target.nonempty
  exact isEmptyElim (e.source.ι (e.iso.inv ⟨y, hy⟩))

/-- The point has `κ_bir ≥ 0`, not the empty value `⊥` (it is its own nice model). -/
theorem zero_le_birationalKodairaDimension_spec_field :
    0 ≤ birationalKodairaDimension (𝟙 (Spec (.of k))) :=
  (kodairaDimension_spec_field (k := k)).symm.le.trans
    (kodairaDimension_le_birationalKodairaDimension _ isNice_id_spec_field)

/-- Characterisation (Case 1 of the definition): `κ(X) = ⊥ = −∞` exactly when `L(mK)` is empty
for every canonical divisor `K` and every `m ≥ 1` (every value of the supremum is a
transcendence degree, never `⊥`). -/
theorem kodairaDimension_eq_bot_iff [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) :
    kodairaDimension f = ⊥ ↔ ∀ K : AlgebraicCycle X ℤ, IsCanonicalDivisor f K → ∀ m : ℕ, 0 < m →
      ∀ g₀ : X.functionField, ¬ (g₀ ≠ 0 ∧ ∀ x, 0 ≤ ord g₀ x + m * K x) := by
  unfold kodairaDimension
  simp only [iSup_eq_bot, WithBot.coe_ne_bot, imp_false]

/-- Test (degenerate, dimension `0`): the point is of general type, `κ = 0 = dim`. -/
theorem isGeneralType_spec_field : IsGeneralType (𝟙 (Spec (.of k))) :=
  ⟨_, 𝟙 _, inferInstance, inferInstance, isNice_id_spec_field, BirationalOver.refl _,
    by rw [kodairaDimension_spec_field, topologicalKrullDim_spec_field]⟩

/-- Degenerate: the empty scheme is not of general type (it has no nice birational model). -/
theorem not_isGeneralType_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) : ¬ IsGeneralType f := by
  rintro ⟨Y, g, hY, -, -, ⟨e, -⟩, -⟩
  obtain ⟨y, hy⟩ := e.dense_target.nonempty
  exact isEmptyElim (e.source.ι (e.iso.inv ⟨y, hy⟩))

/-- Test (degenerate, dimension `0`): over an algebraically closed `k` the point is a minimal
model (its canonical divisor `0` is nef; Definition 9.3.17 is in arbitrary dimension). -/
theorem isMinimalModel_spec_field [IsAlgClosed k] : IsMinimalModel (𝟙 (Spec (.of k))) :=
  ⟨isNice_id_spec_field, inferInstance, inferInstance, 0,
    (isCanonicalDivisor_spec_field_iff 0).mpr rfl,
    fun Z _ _ _ _ ↦ ⟨0, le_rfl, isIntersectionNumber_zero Z _⟩⟩

/-- Non-instance (degenerate): the empty scheme is not a minimal model (a nice variety is
geometrically integral, hence integral, hence nonempty). -/
theorem not_isMinimalModel_of_isEmpty [IsAlgClosed k] [IsEmpty X] (f : X ⟶ Spec (.of k)) :
    ¬ IsMinimalModel f := by
  rintro ⟨hf, -⟩
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  obtain ⟨x⟩ : Nonempty X := inferInstance
  exact isEmptyElim x

/-- Non-instance: nothing is a ruled surface over the point (`ℙ¹_k → Spec k` is a `ℙ¹`-bundle, but
the base of a ruled surface is a curve). -/
theorem not_isRuledSurface_spec_field (π : X ⟶ Spec (.of k)) :
    ¬ IsRuledSurface (𝟙 (Spec (.of k))) π := by
  rintro ⟨-, h, -⟩
  rw [topologicalKrullDim_spec_field] at h
  exact absurd h (by decide)

/-- Non-instance (the local-triviality clause): the empty scheme is not a ruled surface. The nice
base `C` has a point `x`; its chart `π⁻¹(U) ≅ ℙ¹_R` over `Spec R ≅ U ∋ x` has the point `[1 : 1]`
over the image of `x` in `Spec R`, so `π⁻¹(U) ⊆ X` is nonempty. -/
theorem not_isRuledSurface_of_isEmpty {C : Scheme.{u}} [IsEmpty X] (c : C ⟶ Spec (.of k))
    (π : X ⟶ C) : ¬ IsRuledSurface c π := by
  rintro ⟨_, -, h⟩
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  obtain ⟨x⟩ : Nonempty C := inferInstance
  obtain ⟨R, U, e, t, hx, -⟩ := h x
  obtain ⟨p, -⟩ := exists_section_proj R (0 : Fin 2)
  exact isEmptyElim ((π ⁻¹ᵁ U).ι (t.inv (p (e.inv ⟨x, hx⟩))))

/-- Degenerate: the empty scheme is not bielliptic: `E₁ × E₂` has the `kᵃˡ`-point `(0, 0)`, and
`E₁ × E₂ → X_{kᵃˡ} → X`. -/
theorem not_isBielliptic_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) : ¬ IsBielliptic f := by
  rintro ⟨D⟩
  let _ := D.grpE₁
  let _ := D.grpE₂
  obtain ⟨p⟩ := nonempty_spec_field (k := AlgebraicClosure k)
  exact isEmptyElim
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
      ((lift (MonObj.one (X := D.E₁)) (MonObj.one (X := D.E₂)) ≫ D.π).left p))

/-- Non-instance: the point `Spec k` is not bielliptic. Over the point `X_{kᵃˡ}` the torsor
isomorphism `G × P ≅ P ×_X P = P × P` (`P = E₁ × E₂`) yields `u : E₁ ⟶ G` with `u ≫ ι = 𝟙`
(the fibre over `(0, 0)` of `(x, 0)`), so the closed immersion `ι : G ⟶ E₁` is an isomorphism and
`E₁` would be finite over `kᵃˡ`, of dimension `0`, not `1`. UNINHABITED-BLOCK (A4 v2) until
W1-structure/nt/BiellipticData closes. -/
theorem not_isBielliptic_id_spec_field : ¬ IsBielliptic (𝟙 (Spec (.of k))) := by
  rintro ⟨D⟩
  let _ := D.grpE₁
  let _ := D.grpE₂
  let _ := D.grpG
  let _ := D.modE₂
  let j : D.E₁ ⟶ D.E₁ ⊗ D.E₂ := lift (𝟙 _) (toUnit _ ≫ MonObj.one)
  let p₀ : D.E₁ ⟶ D.E₁ ⊗ D.E₂ := toUnit _ ≫ lift MonObj.one MonObj.one
  have : IsIso (pullback.snd (𝟙 (Spec (.of k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) := inferInstance
  have hj : j ≫ D.π = p₀ ≫ D.π := by
    ext
    rw [← cancel_mono (pullback.snd (𝟙 (Spec (.of k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))]
    have h₁ := Over.w (j ≫ D.π)
    have h₂ := Over.w (p₀ ≫ D.π)
    simp only [Over.mk_hom] at h₁ h₂
    rw [h₁, h₂]
  have := D.π_torsor
  let s : D.E₁ ⟶ D.G ⊗ (D.E₁ ⊗ D.E₂) :=
    pullback.lift j p₀ hj ≫ inv (pullback.lift _ _ D.π_inv)
  have hsA : s ≫ lift (lift (fst D.G _ ≫ D.ι) (snd D.G _ ≫ fst _ _) ≫ MonObj.mul)
      (lift (fst D.G _) (snd D.G _ ≫ snd _ _) ≫ ModObj.smul (M := D.G) (X := D.E₂)) = j := by
    simp only [s, Category.assoc]
    rw [(IsIso.inv_comp_eq _).mpr (pullback.lift_fst _ _ D.π_inv).symm, pullback.lift_fst]
  have hs₂ : s ≫ snd D.G (D.E₁ ⊗ D.E₂) = p₀ := by
    simp only [s, Category.assoc]
    rw [(IsIso.inv_comp_eq _).mpr (pullback.lift_snd _ _ D.π_inv).symm, pullback.lift_snd]
  have key : (s ≫ fst D.G (D.E₁ ⊗ D.E₂)) ≫ D.ι = 𝟙 D.E₁ := by
    have h := congrArg (· ≫ fst D.E₁ D.E₂) hsA
    simp only [Category.assoc, lift_fst, j] at h
    rw [← h, comp_lift_assoc, ← Category.assoc s (snd D.G (D.E₁ ⊗ D.E₂)), hs₂]
    simp only [p₀, Category.assoc, lift_fst]
    rw [← Category.assoc s, MonObj.lift_comp_one_right]
  have : IsSplitEpi D.ι.left :=
    .mk' ⟨(s ≫ fst D.G (D.E₁ ⊗ D.E₂)).left, by rw [← Over.comp_left, key, Over.id_left]⟩
  have := D.ι_closed
  have : Mono D.ι.left := ((IsClosedImmersion.iff_isFinite_and_mono _).1 this).2
  have : IsIso D.ι.left := isIso_of_mono_of_isSplitEpi _
  have := D.finite
  have : IsFinite D.E₁.hom := by
    rw [← IsIso.inv_hom_id_assoc D.ι.left D.E₁.hom, Over.w D.ι]
    infer_instance
  have h₁ := D.elliptic.1.2
  have h₀ := topologicalKrullDim_le_zero_of_isFinite D.E₁.hom
  rw [h₁] at h₀
  exact absurd h₀ (by decide)

end MinimalSanity

end AlgebraicGeometry

namespace ComplementaryLemmas.MinimalSurface

open AlgebraicGeometry CategoryTheory Limits Scheme

variable {X Y S : Scheme.{u}}

/-- An affine regular surface is relatively minimal: a proper birational morphism from it is finite. -/
theorem isRelativelyMinimal_of_isAffine [IsAffine X] (h : X.IsRegularSurface) :
    X.IsRelativelyMinimal :=
  ⟨h, fun Y f hY _ ⟨V, hV, _, _⟩ => isIso_of_isProper_of_isAffine f V (by
    have := hY.toIsIntegral
    exact hV.nonempty)⟩

/-- A relatively minimal surface is minimal over itself. -/
theorem isMinimal_id (h : X.IsRelativelyMinimal) : IsMinimal (𝟙 X) := by
  refine ⟨h, fun Y t e he _ => ⟨t, Category.comp_id t,
    toRationalMap_eq_of_comp_eq e.toPartialMap t ?_⟩⟩
  rw [PartialIso.IsOver, Category.comp_id] at he
  exact he.symm

/-- The affine plane over `ℚ` is minimal over itself. -/
theorem isMinimal_id_affinePlane : IsMinimal (𝟙 (Spec (.of (MvPolynomial (Fin 2) ℚ)))) :=
  isMinimal_id (isRelativelyMinimal_of_isAffine isRegularSurface_affinePlane)

/-- Two minimal surfaces over `S` which are birational over `S` are isomorphic over `S`. -/
theorem exists_iso_of_isMinimal {s : X ⟶ S} {t : Y ⟶ S} (hs : IsMinimal s) (ht : IsMinimal t)
    (e : X.PartialIso Y) (he : e.IsOver s t) : ∃ f : X ≅ Y, f.hom ≫ t = s := by
  have := hs.1.1
  have := ht.1.1
  obtain ⟨f, hf, hfe⟩ := ht.2 X s e he hs.1.1
  obtain ⟨g, hg, hge⟩ := hs.2 Y t e.symm he.symm ht.1.1
  have hfe := comp_eq_of_toRationalMap_eq e.toPartialMap f hfe
  have hge := comp_eq_of_toRationalMap_eq e.symm.toPartialMap g hge
  change e.source.ι ≫ f = e.iso.hom ≫ e.target.ι at hfe
  change e.target.ι ≫ g = e.iso.inv ≫ e.source.ι at hge
  have := Opens.isDominant_ι e.dense_source
  have := Opens.isDominant_ι e.dense_target
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · refine ext_of_isDominant_of_isSeparated (terminal.from X) (terminal.hom_ext _ _) e.source.ι ?_
    rw [reassoc_of% hfe, hge, Iso.hom_inv_id_assoc, Category.comp_id]
  · refine ext_of_isDominant_of_isSeparated (terminal.from Y) (terminal.hom_ext _ _) e.target.ι ?_
    rw [reassoc_of% hge, hfe, Iso.inv_hom_id_assoc, Category.comp_id]

/-- A proper open subscheme of a regular surface over `S` is not minimal over `S`. -/
theorem eq_top_of_isMinimal (hX : X.IsRegularSurface) (s : X ⟶ S) (U : X.Opens)
    (h : IsMinimal (U.ι ≫ s)) : U = ⊤ := by
  have := h.1.1
  obtain ⟨x⟩ : Nonempty U := inferInstance
  have hU : Dense (U : Set X) := U.isOpen.dense ⟨x.1, x.2⟩
  obtain ⟨g, -, hg⟩ := h.2 X s (U.partialIsoOfDense hU).symm (PartialIso.IsOver.symm rfl) hX
  have hg : U.ι ≫ g = U.toScheme.topIso.inv ≫ (⊤ : U.toScheme.Opens).ι :=
    comp_eq_of_toRationalMap_eq _ g hg
  have := Opens.isDominant_ι hU
  have key : g ≫ U.ι = 𝟙 X := by
    refine ext_of_isDominant_of_isSeparated (terminal.from X) (terminal.hom_ext _ _) U.ι ?_
    rw [reassoc_of% hg, Category.comp_id]
    exact U.toScheme.topIso.inv_hom_id_assoc U.ι
  refine top_unique fun y _ => ?_
  have := (g y).2
  rwa [← show U.ι (g y) = y from congr($key y)]

/-- The complement of a line in the affine plane over `ℚ` is not minimal over `ℚ`, nor over another base
of the plane. -/
theorem not_isMinimal_basicOpen {S : Scheme.{0}} (s : Spec (.of (MvPolynomial (Fin 2) ℚ)) ⟶ S) :
    ¬ IsMinimal (Scheme.Opens.ι (X := Spec (.of (MvPolynomial (Fin 2) ℚ)))
      (PrimeSpectrum.basicOpen (.X 0)) ≫ s) := fun h => by
  have h0 : ¬ IsUnit (.X 0 : MvPolynomial (Fin 2) ℚ) := fun hu => by
    simpa using hu.map (MvPolynomial.eval 0)
  obtain ⟨I, hI, hX⟩ := exists_max_ideal_of_mem_nonunits h0
  exact (eq_top_of_isMinimal isRegularSurface_affinePlane s _ h).ge
    (x := (⟨I, hI.isPrime⟩ : PrimeSpectrum _)) trivial hX

/-- The spectrum of the ring of power series in two variables over a field is a regular surface. -/
theorem isRegularSurface_powerSeries (k : Type u) [Field k] :
    (Spec (.of (MvPowerSeries (Fin 2) k))).IsRegularSurface :=
  have := IsRegularLocalRing.isDomain (MvPowerSeries (Fin 2) k)
  have := IsRegularLocalRing.isRegularRing (MvPowerSeries (Fin 2) k)
  { isRegular_spec (.of (MvPowerSeries (Fin 2) k)) with
    topologicalKrullDim_eq_two := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
      (ringKrullDim_powerSeries k) }

/-- The spectrum of the ring of power series in two variables over a field is minimal over the field. -/
theorem isMinimal_powerSeries (k : Type u) [Field k] :
    IsMinimal (Spec.map (CommRingCat.ofHom (algebraMap k (MvPowerSeries (Fin 2) k)))) := by
  refine ⟨isRelativelyMinimal_of_isAffine (isRegularSurface_powerSeries k), fun Y t e he hY => ?_⟩
  obtain ⟨y, hy⟩ := e.dense_source.nonempty
  have : Nonempty e.source := ⟨y, hy⟩
  have hr (r : MvPowerSeries (Fin 2) k) : ∃ a : Γ(Y, ⊤), e.source.ι.appTop a =
      (e.iso.hom ≫ e.target.ι).appTop ((Scheme.ΓSpecIso _).inv r) := by
    let φ : MvPowerSeries (Fin 2) k →+* Γ(e.source, ⊤) :=
      ((Scheme.ΓSpecIso _).inv ≫ (e.iso.hom ≫ e.target.ι).appTop).hom
    have hs : (Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop ≫ e.source.ι.appTop =
        CommRingCat.ofHom (algebraMap k (MvPowerSeries (Fin 2) k)) ≫ CommRingCat.ofHom φ := by
      rw [← Scheme.Hom.comp_appTop, ← he, ← Category.assoc, Scheme.Hom.comp_appTop,
        ← Scheme.ΓSpecIso_inv_naturality_assoc]
      rfl
    let a := t.appTop ((Scheme.ΓSpecIso (.of k)).inv (r.constantCoeff - 1))
    have ha : e.source.ι.appTop a = φ (.C (r.constantCoeff - 1)) := congr($hs _)
    obtain ⟨b, hb⟩ := exists_appTop_eq_of_forall_pow e.source
      (φ (r - MvPowerSeries.C (r.constantCoeff - 1))) fun n => by
        obtain ⟨m, hm, hm0⟩ : ∃ m > n, (m : k) ≠ 0 := by
          by_cases h : ((n + 1 : ℕ) : k) = 0
          · exact ⟨n + 2, by omega, by rw [show n + 2 = n + 1 + 1 from rfl, Nat.cast_succ, h]; simp⟩
          · exact ⟨n + 1, by omega, h⟩
        obtain ⟨w, hw⟩ := exists_pow_eq (f := r - MvPowerSeries.C (r.constantCoeff - 1))
          (by simp) hm0
        exact ⟨m, hm, φ w, by rw [← map_pow, hw]⟩
    exact ⟨a + b, by rw [map_add, ha, hb, ← map_add, add_sub_cancel]; rfl⟩
  obtain ⟨g, hg⟩ := exists_comp_eq_of_forall e.source (e.iso.hom ≫ e.target.ι) hr
  refine ⟨g, ?_, toRationalMap_eq_of_comp_eq e.toPartialMap g hg⟩
  have := Opens.isDominant_ι e.dense_source
  refine ext_of_isDominant_of_isSeparated (terminal.from _) (terminal.hom_ext _ _) e.source.ι ?_
  rw [reassoc_of% hg, he]

end ComplementaryLemmas.MinimalSurface
