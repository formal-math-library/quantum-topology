import Canon.AlgebraicGeometry.Variety.RationallyConnected
import Canon.Lemmas.ComplementaryLemmas.FermatCubic.RationalCurve
import Canon.Lemmas.ComplementaryLemmas.RationallyConnected.Chain
import Canon.Lemmas.ComplementaryLemmas.RationallyConnected.NoCurves
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree

universe u

open CategoryTheory Limits Order

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace RationallyConnectedSanity

/-- `Spec k` is nonempty. -/
theorem nonempty_spec_field : Nonempty (Spec (.of k)) :=
  inferInstanceAs (Nonempty (PrimeSpectrum k))

/-- Affine space over a nonempty scheme is nonempty. -/
theorem nonempty_affineSpace_of_nonempty (n : Type u) (S : Scheme.{u}) [Nonempty S] :
    Nonempty 𝔸(n; S) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨x, -⟩ := (𝔸(n; S) ↘ S).surjective s
  exact ⟨x⟩

/-- `𝔸ⁿ_k` is integral. -/
theorem isIntegral_affineSpace_spec_field (n : ℕ) :
    IsIntegral 𝔸(ULift.{u} (Fin n); Spec (.of k)) := by
  have := nonempty_spec_field (k := k)
  have := nonempty_affineSpace_of_nonempty (ULift.{u} (Fin n)) (Spec (.of k))
  exact isIntegral_of_isOpenImmersion (AffineSpace.SpecIso (ULift.{u} (Fin n)) (.of k)).hom

/-- The one-point space `Spec k` has Krull dimension `0`. -/
theorem topologicalKrullDim_spec_field : topologicalKrullDim (Spec (.of k)) = 0 := by
  change topologicalKrullDim (PrimeSpectrum k) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k)]

/-- `Spec k → Spec k` is geometrically integral: every base change is `Spec K`. -/
theorem geometricallyIntegral_id_spec_field : GeometricallyIntegral (𝟙 (Spec (.of k))) := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  have : IsIso snd := h.isIso_snd_of_isIso
  obtain ⟨p⟩ := nonempty_spec_field (k := K)
  have : Nonempty Z := ⟨inv snd p⟩
  exact isIntegral_of_isOpenImmersion snd

/-- `k(Spec k)` is one-dimensional over `k` (through `k → Γ(Spec k) → k(Spec k)`): a family
containing every nonzero element spans a line. -/
theorem finrank_span_functionField_spec_field :
    letI : Nonempty (⊤ : (Spec (.of k)).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
    letI : Algebra k (Spec (.of k)).functionField :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appTop (𝟙 (Spec (.of k))) ≫
        (Spec (.of k)).germToFunctionField ⊤).hom.toAlgebra
    ∀ S : Set (Spec (.of k)).functionField, (∀ g, g ≠ 0 → g ∈ S) →
      Module.finrank k (Submodule.span k S) = 1 := by
  let _ : Nonempty (⊤ : (Spec (.of k)).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  let _ : Algebra k (Spec (.of k)).functionField :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appTop (𝟙 (Spec (.of k))) ≫
      (Spec (.of k)).germToFunctionField ⊤).hom.toAlgebra
  intro S hS
  have hfr := functionField_isFractionRing_of_isAffineOpen (Spec (.of k)) ⊤ (isAffineOpen_top _)
  have hfield : IsField Γ(Spec (.of k), ⊤) := MulEquiv.isField (Field.toIsField k)
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv
  have h1 := (IsFractionRing.surjective_iff_isField (R := Γ(Spec (.of k), ⊤))
    (K := (Spec (.of k)).functionField)).mpr hfield
  have h2 : Function.Surjective
      ((Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appTop (𝟙 (Spec (.of k)))).hom := by
    rw [Scheme.Hom.id_appTop, Category.comp_id]
    exact (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective
  have hsurj : Function.Surjective (algebraMap k (Spec (.of k)).functionField) := by
    rw [RingHom.algebraMap_toAlgebra, ← Category.assoc, CommRingCat.hom_comp, RingHom.coe_comp]
    exact h1.comp h2
  have hspan : Submodule.span k S = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
    by_cases hv : v = 0
    · rw [hv]; exact zero_mem _
    · exact Submodule.subset_span (hS v hv)
  rw [hspan, finrank_top]
  exact (LinearEquiv.ofBijective (Algebra.linearMap k (Spec (.of k)).functionField)
    ⟨(algebraMap k _).injective, hsurj⟩).finrank_eq.symm.trans (Module.finrank_self k)

/-- A principal divisor is `div h` for a single `h`: the generators are closed under sums and
negatives (`ord` is additive on `k(X)ˣ`). -/
theorem exists_ord_eq_of_mem_principalDivisors [IsIntegral X] [IsLocallyNoetherian X]
    {D : AlgebraicCycle X ℤ} (hD : D ∈ X.principalDivisors) :
    ∃ h : X.functionField, h ≠ 0 ∧ ∀ x, D x = Scheme.ord h x := by
  have hone : ∀ x : X, Scheme.ord (1 : X.functionField) x = 0 := fun x ↦ by
    have h := Scheme.ord_mul (x := x) (one_ne_zero (α := X.functionField)) one_ne_zero
    rw [one_mul] at h
    omega
  induction hD using AddSubgroup.closure_induction with
  | mem D hD => exact hD
  | zero => exact ⟨1, one_ne_zero, fun x ↦ by simp [hone]⟩
  | add D E _ _ hD hE =>
    obtain ⟨a, ha, hDa⟩ := hD
    obtain ⟨b, hb, hEb⟩ := hE
    exact ⟨a * b, mul_ne_zero ha hb, fun x ↦ by simp [hDa, hEb, Scheme.ord_mul ha hb]⟩
  | neg D _ hD =>
    obtain ⟨a, ha, hDa⟩ := hD
    refine ⟨a⁻¹, inv_ne_zero ha, fun x ↦ ?_⟩
    have h := Scheme.ord_mul (x := x) ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, hone] at h
    simp only [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, hDa]
    omega

/-- A square root of `-1` in `Γ(𝔸¹_κ, U)`, `U ≠ ∅`, forces one in `κ` (`κ[t]` is integrally closed
in `κ(t)`, and evaluating at `0` sends a square root of `-1` in `κ[t]` to one in `κ`). -/
theorem exists_sq_eq_neg_one_of_affineLine {κ : Type u} [Field κ]
    (U : (𝔸(ULift.{u} (Fin 1); Spec (.of κ))).Opens) [Nonempty U]
    (x : Γ(𝔸(ULift.{u} (Fin 1); Spec (.of κ)), U)) (hx : x ^ 2 = -1) :
    ∃ a : κ, a ^ 2 = -1 := by
  have := isIntegral_affineSpace_spec_field (k := κ) 1
  have : Nonempty (⊤ : (𝔸(ULift.{u} (Fin 1); Spec (.of κ))).Opens) :=
    ⟨⟨(Nonempty.some ‹Nonempty U›).1, trivial⟩⟩
  let e : Γ(𝔸(ULift.{u} (Fin 1); Spec (.of κ)), ⊤) ≃+* MvPolynomial (ULift.{u} (Fin 1)) κ :=
    ((Scheme.ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin 1)) κ))).symm ≪≫
      Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of κ)).op).symm
        |>.commRingCatIsoToRingEquiv
  have : IsIntegrallyClosed Γ(𝔸(ULift.{u} (Fin 1); Spec (.of κ)), ⊤) :=
    IsIntegrallyClosed.of_equiv e.symm
  have : IsFractionRing Γ(𝔸(ULift.{u} (Fin 1); Spec (.of κ)), ⊤)
      (𝔸(ULift.{u} (Fin 1); Spec (.of κ))).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ ⊤ (isAffineOpen_top _)
  set y := (𝔸(ULift.{u} (Fin 1); Spec (.of κ))).germToFunctionField U x with hy
  have hy2 : y ^ 2 = -1 := by
    rw [hy, ← map_pow, hx, map_neg, map_one]
  have hint : _root_.IsIntegral Γ(𝔸(ULift.{u} (Fin 1); Spec (.of κ)), ⊤) y := by
    refine ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 two_ne_zero, ?_⟩
    simp [hy2]
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hr2 : r ^ 2 = -1 := by
    apply IsFractionRing.injective Γ(𝔸(ULift.{u} (Fin 1); Spec (.of κ)), ⊤)
      (𝔸(ULift.{u} (Fin 1); Spec (.of κ))).functionField
    rw [map_pow, hr, hy2, map_neg, map_one]
  refine ⟨MvPolynomial.eval (fun _ ↦ 0) (e r), ?_⟩
  rw [← map_pow, ← map_pow, hr2, map_neg, map_one, map_neg, map_one]

/-- On a connected scheme `F` over `T`, a global square root `e` of `-1` is, at every point, the
pull-back of one square root `j ∈ Γ(T)` of `-1`, given that one exists (the loci `e = j`, `e = -j`
are disjoint, closed and cover `F`, since `2` is invertible). -/
theorem exists_basicOpen_sub_eq_bot {F T : Scheme.{u}} [ConnectedSpace F] (s : F ⟶ T)
    (e : Γ(F, ⊤)) (he : e ^ 2 = -1) (h2 : IsUnit (2 : Γ(F, ⊤)))
    (hj : ∃ j : Γ(T, ⊤), j ^ 2 = -1) :
    ∃ j : Γ(T, ⊤), F.basicOpen (e - s.appTop j) = ⊥ := by
  obtain ⟨j, hj⟩ := hj
  set t := s.appTop j with ht_def
  have ht : t ^ 2 = -1 := by
    rw [ht_def, ← map_pow, hj, map_neg, map_one]
  have htu : IsUnit t := IsUnit.of_mul_eq_one (-t) (by
    rw [mul_neg, ← sq, ht, neg_neg])
  have hinf : F.basicOpen (e - t) ⊓ F.basicOpen (e + t) = ⊥ := by
    rw [← Scheme.basicOpen_mul]
    have : (e - t) * (e + t) = 0 := by
      have : (e - t) * (e + t) = e ^ 2 - t ^ 2 := by ring
      rw [this, he, ht, sub_self]
    rw [this, Scheme.basicOpen_zero]
  have hneg : F.basicOpen (-(e - t)) = F.basicOpen (e - t) := by
    rw [neg_eq_neg_one_mul, Scheme.basicOpen_mul,
      F.basicOpen_of_isUnit (isUnit_one.neg), top_inf_eq]
  have hsup : F.basicOpen (e - t) ⊔ F.basicOpen (e + t) = ⊤ := by
    have h2t : IsUnit ((e + t) + -(e - t)) := by
      have : (e + t) + -(e - t) = 2 * t := by ring
      rw [this]
      exact h2.mul htu
    have := Scheme.basicOpen_add_le (X := F) (f := e + t) (g := -(e - t))
    rw [F.basicOpen_of_isUnit h2t, hneg] at this
    exact top_le_iff.mp (this.trans (sup_comm _ _).le)
  have hinf' : (F.basicOpen (e - t) : Set F) ∩ F.basicOpen (e + t) = ∅ := by
    rw [← TopologicalSpace.Opens.coe_inf, hinf, TopologicalSpace.Opens.coe_bot]
  have hsup' : (F.basicOpen (e - t) : Set F) ∪ F.basicOpen (e + t) = Set.univ := by
    rw [← TopologicalSpace.Opens.coe_sup, hsup, TopologicalSpace.Opens.coe_top]
  have hcompl : IsCompl (F.basicOpen (e - t) : Set F) (F.basicOpen (e + t)) :=
    ⟨disjoint_iff.mpr hinf', codisjoint_iff.mpr hsup'⟩
  have hclopen : IsClopen (F.basicOpen (e - t) : Set F) := by
    refine ⟨⟨?_⟩, (F.basicOpen (e - t)).isOpen⟩
    rw [hcompl.compl_eq]
    exact (F.basicOpen (e + t)).isOpen
  rcases isClopen_iff.mp hclopen with h | h
  · exact ⟨j, TopologicalSpace.Opens.ext (h.trans TopologicalSpace.Opens.coe_bot.symm)⟩
  · refine ⟨-j, ?_⟩
    have : s.appTop (-j) = -t := by
      rw [ht_def, map_neg]
    rw [this, sub_neg_eq_add]
    have hB : (F.basicOpen (e + t) : Set F) = ∅ := by simpa [h] using hinf'
    exact TopologicalSpace.Opens.ext (hB.trans TopologicalSpace.Opens.coe_bot.symm)

/-- `(f ≫ g)^* y = f^* (g^* y)` on global sections. -/
theorem appTop_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (y : Γ(Z, ⊤)) :
    (f ≫ g).appTop y = f.appTop (g.appTop y) := by
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- `D(-a) = D(a)`. -/
theorem basicOpen_neg_top {X : Scheme.{u}} (a : Γ(X, ⊤)) : X.basicOpen (-a) = X.basicOpen a := by
  rw [neg_eq_neg_one_mul, Scheme.basicOpen_mul, X.basicOpen_of_isUnit (isUnit_one.neg),
    top_inf_eq]

/-- An open set of a scheme that is not `⊥` has a point. -/
theorem nonempty_of_ne_bot {X : Scheme.{u}} {V : X.Opens} (h : V ≠ ⊥) : (V : Set X).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  exact fun h' ↦ h (TopologicalSpace.Opens.ext (h'.trans TopologicalSpace.Opens.coe_bot.symm))

/-- `X² + 1` is irreducible over `ℚ` (degree two, no rational root). -/
theorem irreducible_X_sq_add_one_rat : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (Polynomial.X ^ 2 + 1 : Polynomial ℚ) = Polynomial.X ^ 2 + Polynomial.C 1 by simp,
      Polynomial.natDegree_X_pow_add_C]
    decide
  · intro x hx
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hx
    nlinarith [sq_nonneg x]

instance : Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) :=
  ⟨irreducible_X_sq_add_one_rat⟩

/-- `i = root (X² + 1)` satisfies `i² = -1` in `ℚ(i)`. -/
theorem root_sq_gaussianRat :
    AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℚ) ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : Polynomial ℚ)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `2 ≠ 0` in `ℚ(i)`. -/
theorem two_ne_zero_gaussianRat : (2 : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) ≠ 0 := by
  have : (2 : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) = algebraMap ℚ _ 2 := by simp
  rw [this, ne_eq, map_eq_zero_iff _ (algebraMap ℚ _).injective]
  norm_num

end RationallyConnectedSanity

open RationallyConnectedSanity

/-- No point of `Spec k` has codimension one. -/
theorem coheight_spec_field_ne_one (x : Spec (.of k)) : coheight x ≠ 1 := by
  have : coheight x = 0 := coheight_eq_zero.mpr fun y _ ↦ (Subsingleton.elim y x).le
  rw [this]
  exact zero_ne_one

/-- `U ×_T U` is nonempty when `U` is. -/
theorem nonempty_pullback_self {Z T : Scheme.{u}} (hZ : Nonempty Z) (a : Z ⟶ T) :
    Nonempty (pullback (C := Scheme.{u}) a a) := by
  obtain ⟨z⟩ := hZ
  obtain ⟨w, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := a) z z rfl
  exact ⟨w⟩

/-- `Spec k ×_k Spec k` has at most one point. -/
theorem subsingleton_pullback_id_spec_field :
    Subsingleton (pullback (C := Scheme.{u}) (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k)))) :=
  ⟨fun _ _ ↦ (Scheme.homeoOfIso (asIso (pullback.fst (𝟙 (Spec (.of k))) (𝟙 _)))).injective
    (Subsingleton.elim _ _)⟩

/-- A morphism from a nonempty scheme to a scheme with at most one point is dominant. -/
theorem isDominant_of_subsingleton {Z T : Scheme.{u}} (hZ : Nonempty Z) (hT : Subsingleton T)
    (h : Z ⟶ T) : IsDominant h := by
  obtain ⟨z⟩ := hZ
  exact ⟨fun y ↦ subset_closure ⟨z, hT.elim _ _⟩⟩

/-- A rational map to `Spec k` over `k` from a reduced `k`-scheme `s : Z ⟶ Spec k` is `s`. -/
theorem eq_toRationalMap_of_isOver_self {Z : Scheme.{u}} [IsReduced Z] (s : Z ⟶ Spec (.of k))
    (φ : Z ⤏ Spec (.of k))
    (hφ : letI : Z.Over (Spec (.of k)) := ⟨s⟩
      letI : (Spec (.of k)).Over (Spec (.of k)) := ⟨𝟙 _⟩
      φ.IsOver (Spec (.of k))) :
    φ = s.toRationalMap := by
  let _ : Z.Over (Spec (.of k)) := ⟨s⟩
  let _ : (Spec (.of k)).Over (Spec (.of k)) := ⟨𝟙 _⟩
  have := hφ
  have : s.IsOver (Spec (.of k)) := ⟨Category.comp_id s⟩
  have : IsSeparated (Spec (.of k) ↘ Spec (.of k)) := inferInstanceAs (IsSeparated (𝟙 _))
  obtain ⟨ψ, hψ, rfl⟩ := φ.exists_partialMap_over (Spec (.of k))
  rw [Scheme.PartialMap.toRationalMap_eq_iff,
    Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := Spec (.of k))]
  have h : ψ.hom ≫ 𝟙 _ = ψ.domain.ι ≫ s := hψ.comp_over
  rwa [Category.comp_id] at h

/-- The affine line `𝔸¹_k → Spec k` is smooth. -/
theorem smooth_affineLine : Smooth (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) := by
  rw [← Iso.hom_inv_id_assoc (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k))
    (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)), AffineSpace.SpecIso_inv_over]
  have : Smooth (Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin 1)) k))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      ← MvPolynomial.algebraMap_eq, RingHom.smooth_algebraMap]
    constructor <;> infer_instance
  infer_instance

/-- The constant rational curve `𝔸¹_k → Spec k` in the point. -/
noncomputable def constantRationalCurve : RationalCurve (𝟙 (Spec (.of k))) :=
  letI : (Spec (.of k)).Over (Spec (.of k)) := ⟨𝟙 _⟩
  haveI : (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)).IsOver (Spec (.of k)) :=
    ⟨Category.comp_id _⟩
  ⟨(𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)).toRationalMap, inferInstance⟩

/-- Every rational curve in the point `Spec k` is the constant map `𝔸¹_k → Spec k`
(the curve is a `k`-map: a non-identity endomorphism of `k` gives no rational curve). -/
theorem rationalCurve_spec_field_eq (φ : RationalCurve (𝟙 (Spec (.of k)))) :
    φ.1 = (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)).toRationalMap := by
  have := isIntegral_affineSpace_spec_field (k := k) 1
  exact eq_toRationalMap_of_isOver_self _ φ.1 φ.2

/-- The point carries exactly one rational curve. -/
theorem rationalCurve_spec_field_eq_constant (φ : RationalCurve (𝟙 (Spec (.of k)))) :
    φ = constantRationalCurve :=
  Subtype.ext ((rationalCurve_spec_field_eq φ).trans
    (rationalCurve_spec_field_eq constantRationalCurve).symm)

/-- Degenerate case: the empty scheme contains no rational curve (`𝔸¹` is nonempty). -/
theorem isEmpty_rationalCurve_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) :
    IsEmpty (RationalCurve f) := by
  refine ⟨fun φ ↦ ?_⟩
  have := nonempty_spec_field (k := k)
  have := nonempty_affineSpace_of_nonempty (ULift.{u} (Fin 1)) (Spec (.of k))
  obtain ⟨ψ, -⟩ := φ.1.exists_rep
  obtain ⟨x, hx⟩ := ψ.dense_domain.nonempty
  exact isEmptyElim (ψ.hom (⟨x, hx⟩ : ψ.domain))

/-- Every family of rational curves in the point parametrised by `Spec k` is the
structure map `𝔸¹_k → Spec k`. -/
theorem familyOfRationalCurves_spec_field_eq
    (F : FamilyOfRationalCurves (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k)))) :
    F.1 = (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) ≫ 𝟙 _).toRationalMap := by
  have := isIntegral_affineSpace_spec_field (k := k) 1
  exact eq_toRationalMap_of_isOver_self _ F.1 F.2

/-- The constant family over `Spec k` in the point. -/
noncomputable def constantFamily : FamilyOfRationalCurves (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k))) :=
  ⟨(𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)).toPartialMap.toRationalMap,
    ⟨⟨_, ⟨Category.assoc _ _ _⟩, rfl⟩⟩⟩

/-- Degenerate case: the point carries exactly one family over `Spec k`. -/
theorem familyOfRationalCurves_spec_field_eq_constant
    (F : FamilyOfRationalCurves (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k)))) :
    F = constantFamily :=
  Subtype.ext ((familyOfRationalCurves_spec_field_eq F).trans
    (familyOfRationalCurves_spec_field_eq constantFamily).symm)

/-- Degenerate case: the empty scheme carries no family of rational curves over a nonempty base
(`𝔸¹_B` is nonempty, so a rational map from it needs a point of `X`). -/
theorem isEmpty_familyOfRationalCurves_of_isEmpty {B : Scheme.{u}} [IsEmpty X] [Nonempty B]
    (g : B ⟶ Spec (.of k)) (f : X ⟶ Spec (.of k)) : IsEmpty (FamilyOfRationalCurves g f) := by
  refine ⟨fun F ↦ ?_⟩
  have := nonempty_affineSpace_of_nonempty (ULift.{u} (Fin 1)) B
  obtain ⟨ψ, -⟩ := F.1.exists_rep
  obtain ⟨x, hx⟩ := ψ.dense_domain.nonempty
  exact isEmptyElim (ψ.hom (⟨x, hx⟩ : ψ.domain))

/-- The constant rational curve `𝔸¹_k → Spec k → X` at a `k`-point `s` of `X`. -/
noncomputable def sectionRationalCurve (f : X ⟶ Spec (.of k)) (s : Spec (.of k) ⟶ X)
    (hs : s ≫ f = 𝟙 _) : RationalCurve f := by
  letI : X.Over (Spec (.of k)) := ⟨f⟩
  have : (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) ≫ s).IsOver (Spec (.of k)) := ⟨by
    change (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) ≫ s) ≫ f = _
    rw [Category.assoc, hs, Category.comp_id]⟩
  exact ⟨(𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) ≫ s).toRationalMap, inferInstance⟩

/-- Instance: a `k`-point `s(p)` of `X` is joined to itself by the constant curve at `s`. -/
theorem isJoinedByRationalCurve_self_of_section (f : X ⟶ Spec (.of k))
    (s : Spec (.of k) ⟶ X) (hs : s ≫ f = 𝟙 _) (p : Spec (.of k)) :
    IsJoinedByRationalCurve f (s p) (s p) := by
  obtain ⟨a, ha⟩ := (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)).surjective p
  have hmem : s p ∈ closure (Set.range
      (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) ≫ s).toPartialMap.hom) :=
    subset_closure ⟨⟨a, trivial⟩, by
      rw [← ha]; simp only [Scheme.Hom.toPartialMap_hom]; rfl⟩
  exact ⟨sectionRationalCurve f s hs, _, rfl, hmem, hmem⟩

/-- The point of `Spec k` is joined to itself by the constant rational curve. -/
theorem isJoinedByRationalCurve_spec_field (p : Spec (.of k)) :
    IsJoinedByRationalCurve (𝟙 (Spec (.of k))) p p :=
  isJoinedByRationalCurve_self_of_section (𝟙 _) (𝟙 _) (Category.id_comp _) p

/-- Non-instance: the two points of `Spec k ⊔ Spec k` are not joined by a rational curve (the
closure of the image of `𝔸¹` is irreducible, the two points lie in disjoint opens). -/
theorem not_isJoinedByRationalCurve_inl_inr (p q : Spec (.of k)) :
    ¬ IsJoinedByRationalCurve (coprod.desc (𝟙 (Spec (.of k))) (𝟙 _))
      ((coprod.inl : Spec (.of k) ⟶ Spec (.of k) ⨿ Spec (.of k)) p)
      ((coprod.inr : Spec (.of k) ⟶ Spec (.of k) ⨿ Spec (.of k)) q) := by
  rintro ⟨-, ψ, -, hx, hx'⟩
  have := isIntegral_affineSpace_spec_field (k := k) 1
  obtain ⟨z, hz⟩ := ψ.dense_domain.nonempty
  have : Nonempty ψ.domain := ⟨⟨z, hz⟩⟩
  have : IsIntegral ψ.domain := isIntegral_of_isOpenImmersion ψ.domain.ι
  have hirr : IsIrreducible (closure (Set.range ψ.hom)) := by
    rw [isIrreducible_iff_closure, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ ψ.hom.continuous.continuousOn
  obtain ⟨w, -, hw₁, hw₂⟩ := hirr.2 _ _
    (coprod.inl : Spec (.of k) ⟶ Spec (.of k) ⨿ Spec (.of k)).isOpenEmbedding.isOpen_range
    (coprod.inr : Spec (.of k) ⟶ Spec (.of k) ⨿ Spec (.of k)).isOpenEmbedding.isOpen_range
    ⟨_, hx, p, rfl⟩ ⟨_, hx', q, rfl⟩
  exact Set.disjoint_left.mp (isCompl_range_inl_inr (Spec (.of k)) (Spec (.of k))).disjoint
    hw₁ hw₂

/-- Degenerate case: the point `Spec k` is rationally connected (constant family over `B = Spec k`;
the point is not uniruled). -/
theorem isRationallyConnected_spec_field : IsRationallyConnected (𝟙 (Spec (.of k))) := by
  have := isIntegral_affineSpace_spec_field (k := k) 1
  have := nonempty_spec_field (k := k)
  obtain ⟨a₀⟩ := nonempty_affineSpace_of_nonempty (ULift.{u} (Fin 1)) (Spec (.of k))
  have hne : Nonempty
      (Scheme.Hom.toPartialMap (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k))).domain :=
    ⟨⟨a₀, trivial⟩⟩
  refine ⟨inferInstance, Spec (.of k), 𝟙 _, by constructor, inferInstance,
    constantFamily, (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)).toPartialMap, rfl, rfl,
    isDominant_of_subsingleton (nonempty_pullback_self hne _)
      subsingleton_pullback_id_spec_field _⟩

/-- Test (positive-dimensional case of the `ℙⁿ`/`𝔸ⁿ` family): `𝔸¹_k` is rationally connected,
with `B = Spec k` and `F` the identity of `𝔸¹_k`; the pair map `𝔸¹ ×_k 𝔸¹ → 𝔸¹ ×_k 𝔸¹` is an
isomorphism. -/
theorem isRationallyConnected_affineLine :
    IsRationallyConnected (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) := by
  have := isIntegral_affineSpace_spec_field (k := k) 1
  have := nonempty_spec_field (k := k)
  refine ⟨inferInstance, Spec (.of k), 𝟙 _, by constructor, inferInstance,
    ⟨(Scheme.Hom.toPartialMap (𝟙 𝔸(ULift.{u} (Fin 1); Spec (.of k)))).toRationalMap,
      ⟨⟨_, ⟨by simp; rfl⟩, rfl⟩⟩⟩,
    Scheme.Hom.toPartialMap (𝟙 𝔸(ULift.{u} (Fin 1); Spec (.of k))), by simp; rfl, rfl, ?_⟩
  have hι : IsIso (Scheme.Hom.toPartialMap (𝟙 𝔸(ULift.{u} (Fin 1); Spec (.of k)))).hom := by
    rw [Scheme.Hom.toPartialMap_hom, Category.comp_id]
    exact Iso.isIso_hom _
  exact inferInstanceAs (IsDominant (pullback.map _ _ _ _
    (Scheme.Hom.toPartialMap (𝟙 𝔸(ULift.{u} (Fin 1); Spec (.of k)))).hom
    (Scheme.Hom.toPartialMap (𝟙 𝔸(ULift.{u} (Fin 1); Spec (.of k)))).hom (𝟙 (Spec (.of k)))
    (by simp; rfl) (by simp; rfl)))

/-- Degenerate case: the empty scheme is not rationally connected. -/
theorem not_isRationallyConnected_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) :
    ¬ IsRationallyConnected f := by
  rintro ⟨hX, -⟩
  exact not_nonempty_iff.mpr ‹IsEmpty X› hX.nonempty

/-- Degenerate case: the point `Spec k` is separably rationally connected (`𝔸¹ ×_k 𝔸¹ → Spec k`
is smooth); the finite-separable reading of ⸢separably dominant⸣ would fail here. -/
theorem isSeparablyRationallyConnected_spec_field :
    IsSeparablyRationallyConnected (𝟙 (Spec (.of k))) := by
  have := isIntegral_affineSpace_spec_field (k := k) 1
  have := nonempty_spec_field (k := k)
  have := smooth_affineLine (k := k)
  obtain ⟨a₀⟩ := nonempty_affineSpace_of_nonempty (ULift.{u} (Fin 1)) (Spec (.of k))
  have hne : Nonempty
      (Scheme.Hom.toPartialMap (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k))).domain :=
    ⟨⟨a₀, trivial⟩⟩
  refine ⟨inferInstance, Spec (.of k), 𝟙 _, by constructor, inferInstance,
    constantFamily, (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)).toPartialMap, rfl, rfl, ?_⟩
  intro Φ
  refine ⟨isDominant_of_subsingleton (nonempty_pullback_self hne _)
    subsingleton_pullback_id_spec_field _, ⊤, by simp, ?_⟩
  have hs : Smooth (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)).toPartialMap.hom := by
    change Smooth ((Scheme.topIso _).hom ≫ _)
    infer_instance
  have hΦ : Φ = Φ ≫ pullback.fst (𝟙 (Spec (.of k))) (𝟙 _) ≫
      inv (pullback.fst (𝟙 (Spec (.of k))) (𝟙 _)) := by
    simp
  rw [hΦ]
  simp only [Φ, pullback.lift_fst_assoc]
  infer_instance

/-- A separably rationally connected scheme is rationally connected. -/
theorem isRationallyConnected_of_isSeparablyRationallyConnected (f : X ⟶ Spec (.of k))
    (h : IsSeparablyRationallyConnected f) : IsRationallyConnected f := by
  obtain ⟨hX, B, g, h₁, h₂, F, ψ, hψ, hF, hdom, -⟩ := h
  exact ⟨hX, B, g, h₁, h₂, F, ψ, hψ, hF, hdom⟩

/-- Degenerate case: the empty scheme is not separably rationally connected. -/
theorem not_isSeparablyRationallyConnected_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) :
    ¬ IsSeparablyRationallyConnected f := by
  rintro ⟨hX, -⟩
  exact not_nonempty_iff.mpr ‹IsEmpty X› hX.nonempty

/-- Degenerate case: the empty scheme is not rationally chain connected. -/
theorem not_isRationallyChainConnected_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) :
    ¬ IsRationallyChainConnected f := by
  rintro ⟨hX, -⟩
  exact not_nonempty_iff.mpr ‹IsEmpty X› hX.nonempty

/-- A rationally connected scheme is rationally chain connected. -/
theorem isRationallyChainConnected_of_isRationallyConnected (f : X ⟶ Spec (.of k))
    (h : IsRationallyConnected f) : IsRationallyChainConnected f :=
  ComplementaryLemmas.RationallyConnected.isRationallyChainConnected h

/-- The affine line is rationally chain connected, although every everywhere defined map to it from
a proper connected curve is constant. -/
theorem isRationallyChainConnected_affineLine :
    IsRationallyChainConnected (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) :=
  isRationallyChainConnected_of_isRationallyConnected _ isRationallyConnected_affineLine

/-- A point is rationally chain connected. -/
theorem isRationallyChainConnected_spec_field :
    IsRationallyChainConnected (𝟙 (Spec (.of k))) :=
  isRationallyChainConnected_of_isRationallyConnected _ isRationallyConnected_spec_field

/-- The Fermat cubic, an elliptic curve over an algebraically closed field, is not rationally chain
connected: it contains no rational curve. -/
theorem not_isRationallyChainConnected_fermatCubic [IsAlgClosed k] (h3 : (3 : k) ≠ 0) :
    ¬ IsRationallyChainConnected
      (FurtherNotions.WeierstrassScheme.structureMap (ComplementaryLemmas.fermatCubic k)) := fun h ↦ by
  have := ComplementaryLemmas.nontrivial_fermatCubic (k := k)
  exact not_subsingleton _
    (ComplementaryLemmas.RationallyConnected.subsingleton_of_isRationallyChainConnected
      (ComplementaryLemmas.subsingleton_range_fermatCubic h3) h)

/-- A square root of `-1` on a nonempty open part `T` of the affine line over `κ` forces one in
`κ`. -/
theorem RationallyConnectedSanity.exists_sq_eq_neg_one_of_isOpenImmersion {κ : Type u} [Field κ]
    {T : Scheme.{u}} [Nonempty T] (j : T ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of κ))) [IsOpenImmersion j]
    (x : Γ(T, ⊤)) (hx : x ^ 2 = -1) : ∃ a : κ, a ^ 2 = -1 := by
  have : Nonempty j.opensRange := ⟨⟨_, Nonempty.some ‹Nonempty T›, rfl⟩⟩
  exact exists_sq_eq_neg_one_of_affineLine j.opensRange
    (j.opensRange.topIso.hom (j.isoOpensRange.inv.appTop x))
    (by simp only [← map_pow, hx, map_neg, map_one])

/-- Non-instance: a field `L ⊇ k` with `i² = -1` and a `k`-automorphism `i ↦ -i` is not
rationally chain connected over `k`. Over a closed `b ∈ B` the part of the fibre `C_b` where `ψ` is
defined is connected and meets a `κ(b)`-rational curve, so `ψ^* i` is, on all of it, the pull-back
of one `j ∈ κ(b)`; hence `i ⊗ 1 = 1 ⊗ i` on `U ×_B U` over closed points, hence everywhere (closed
points are dense, Jacobson), while `(id, σ)` gives a point of `X ×_k X` where `i ⊗ 1 ≠ 1 ⊗ i`. -/
theorem not_isRationallyChainConnected_spec_of_sq_eq_neg_one {k L : Type u} [Field k] [Field L]
    [Algebra k L] (i : L) (hi : i ^ 2 = -1) (σ : L →ₐ[k] L) (hσ : σ i = -i) (h2 : (2 : L) ≠ 0) :
    ¬ IsRationallyChainConnected (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
  rintro ⟨-, B, C, g, π, hg, -, hπ, hfib, ψ, hψ, hconn, hdom⟩
  set i' : Γ(Spec (.of L), ⊤) := (Scheme.ΓSpecIso (.of L)).inv i with hi'_def
  have hi' : i' ^ 2 = -1 := by rw [hi'_def, ← map_pow, hi, map_neg, map_one]
  have h2' : IsUnit (2 : Γ(Spec (.of L), ⊤)) := by
    have := (Ne.isUnit h2).map (Scheme.ΓSpecIso (.of L)).inv.hom
    rwa [map_ofNat] at this
  have : LocallyOfFiniteType g := hg.toLocallyOfFiniteType
  have : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace g
  generalize hρ : ψ.domain.ι ≫ π = ρ at hconn
  have : LocallyOfFiniteType ρ := hρ ▸ inferInstance
  have : JacobsonSpace (pullback ρ ρ : Scheme.{u}) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.fst ρ ρ ≫ ρ)
  set d : Γ(pullback ρ ρ, ⊤) :=
    (pullback.fst ρ ρ ≫ ψ.hom).appTop i' - (pullback.snd ρ ρ ≫ ψ.hom).appTop i' with hd
  have hA : (pullback ρ ρ).basicOpen d = ⊥ := by
    by_contra hne
    obtain ⟨w, hwd, hwc⟩ := nonempty_inter_closedPoints (nonempty_of_ne_bot hne)
      ((pullback ρ ρ).basicOpen d).isOpen.isLocallyClosed
    have hb : IsClosed {(pullback.fst ρ ρ ≫ ρ) w} :=
      (pullback.fst ρ ρ ≫ ρ).closePoints_subset_preimage_closedPoints hwc
    set q := pullback.fst ρ ρ ≫ ρ with hq
    set b := q w with hb_def
    have := hconn b hb
    have : ConnectedSpace (ρ.fiber b) :=
      { toNonempty := ⟨(ρ.fiberHomeo b).symm ⟨pullback.fst ρ ρ w, rfl⟩⟩ }
    have hjex : ∃ j : Γ(Spec (B.residueField b), ⊤), j ^ 2 = -1 := by
      have hc : π (ψ.domain.ι (pullback.fst ρ ρ w)) = b := by
        rw [← Scheme.Hom.comp_apply, hρ]; rfl
      obtain ⟨-, χ, -, hχ, -⟩ := (hfib b hb).2 ((π.fiberHomeo b).symm ⟨_, hc⟩)
      have hc' : π.fiberι b ((π.fiberHomeo b).symm ⟨_, hc⟩) ∈ ψ.domain := by
        rw [π.fiberι_fiberHomeo_symm]
        exact (pullback.fst ρ ρ w).2
      obtain ⟨_, ho, o, rfl⟩ := mem_closure_iff.mp hχ _ (π.fiberι b ⁻¹ᵁ ψ.domain).isOpen hc'
      let O := χ.hom ⁻¹ᵁ π.fiberι b ⁻¹ᵁ ψ.domain
      let m : O.toScheme ⟶ Spec (.of L) :=
        (χ.hom ∣_ (π.fiberι b ⁻¹ᵁ ψ.domain)) ≫ (π.fiberι b ∣_ ψ.domain) ≫ ψ.hom
      have hO : IsOpenImmersion (O.ι ≫ χ.domain.ι) := inferInstance
      obtain ⟨a, ha⟩ := @exists_sq_eq_neg_one_of_isOpenImmersion (B.residueField b) _ O.toScheme
        ⟨⟨o, ho⟩⟩ (O.ι ≫ χ.domain.ι) hO (m.appTop i') (by rw [← map_pow, hi', map_neg, map_one])
      refine ⟨(Scheme.ΓSpecIso (B.residueField b)).inv (id a : B.residueField b), ?_⟩
      have ha' : (id a : B.residueField b) ^ 2 = -1 := ha
      rw [← map_pow, ha', map_neg, map_one]
    have h2F : IsUnit (2 : Γ(ρ.fiber b, ⊤)) := by
      have := h2'.map (ρ.fiberι b ≫ ψ.hom).appTop.hom
      rwa [map_ofNat] at this
    obtain ⟨j, hj⟩ := exists_basicOpen_sub_eq_bot (ρ.fiberToSpecResidueField b)
      ((ρ.fiberι b ≫ ψ.hom).appTop i') (by rw [← map_pow, hi', map_neg, map_one]) h2F hjex
    set J := j
    have hfac : q.fiberι b ≫ q = q.fiberToSpecResidueField b ≫ B.fromSpecResidueField b :=
      q.fiber_fac b
    have key : ∀ (ℓ : q.fiber b ⟶ ρ.fiber b) (m : pullback ρ ρ ⟶ ψ.domain),
        ℓ ≫ ρ.fiberι b = q.fiberι b ≫ m →
        ℓ ≫ ρ.fiberToSpecResidueField b = q.fiberToSpecResidueField b →
        (q.fiber b).basicOpen ((q.fiberι b ≫ m ≫ ψ.hom).appTop i' -
          (q.fiberToSpecResidueField b).appTop J) = ⊥ := by
      intro ℓ m h₁ h₂
      have := congrArg (ℓ ⁻¹ᵁ ·) hj
      dsimp only at this
      rw [Scheme.preimage_basicOpen_top, Scheme.Hom.preimage_bot, map_sub] at this
      have e1 : ℓ.appTop ((ρ.fiberι b ≫ ψ.hom).appTop i') =
          (q.fiberι b ≫ m ≫ ψ.hom).appTop i' := by
        rw [← Category.assoc, ← h₁, Category.assoc]
        exact (appTop_comp_apply _ _ _).symm
      have e2 : ℓ.appTop ((ρ.fiberToSpecResidueField b).appTop J) =
          (q.fiberToSpecResidueField b).appTop J := by
        rw [← h₂]
        rfl
      rwa [e1, e2] at this
    have hb1 := key (pullback.lift (q.fiberι b ≫ pullback.fst ρ ρ) (q.fiberToSpecResidueField b)
      (by rw [Category.assoc]; exact hfac)) (pullback.fst ρ ρ)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    have hb2 := key (pullback.lift (q.fiberι b ≫ pullback.snd ρ ρ) (q.fiberToSpecResidueField b)
      (by rw [Category.assoc, ← pullback.condition]; exact hfac)) (pullback.snd ρ ρ)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    have hι : (q.fiberι b).appTop d =
        ((q.fiberι b ≫ pullback.fst ρ ρ ≫ ψ.hom).appTop i' -
          (q.fiberToSpecResidueField b).appTop J) +
        -((q.fiberι b ≫ pullback.snd ρ ρ ≫ ψ.hom).appTop i' -
          (q.fiberToSpecResidueField b).appTop J) := by
      rw [hd, map_sub, ← appTop_comp_apply, ← appTop_comp_apply]
      ring
    have hbot : (q.fiber b).basicOpen ((q.fiberι b).appTop d) = ⊥ := by
      rw [hι]
      refine eq_bot_iff.mpr ((Scheme.basicOpen_add_le ..).trans ?_)
      rw [basicOpen_neg_top, hb1, hb2, bot_sup_eq]
    have hmem : q.asFiber w ∈ q.fiberι b ⁻¹ᵁ (pullback ρ ρ).basicOpen d := by
      rw [Scheme.Hom.mem_preimage, q.fiberι_asFiber]
      exact hwd
    rw [Scheme.preimage_basicOpen_top, hbot] at hmem
    exact hmem
  set f := Spec.map (CommRingCat.ofHom (algebraMap k L)) with hf
  set W := (pullback f f).basicOpen
    ((pullback.fst f f).appTop i' - (pullback.snd f f).appTop i') with hW
  have hσf : 𝟙 _ ≫ f = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ f := by
    rw [Category.id_comp, hf, ← Spec.map_comp]
    congr 1
    ext x
    simp
  have hWne : (W : Set (pullback f f : Scheme.{u})).Nonempty := by
    set m := pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom σ.toRingHom)) hσf
    have hm : m ⁻¹ᵁ W = ⊤ := by
      rw [hW, Scheme.preimage_basicOpen_top, map_sub, ← appTop_comp_apply,
        ← appTop_comp_apply, pullback.lift_fst, pullback.lift_snd, Scheme.Hom.id_appTop]
      apply Scheme.basicOpen_of_isUnit
      have : (Spec.map (CommRingCat.ofHom σ.toRingHom)).appTop i' = -i' := by
        rw [hi'_def]
        change ((Scheme.ΓSpecIso (.of L)).inv ≫
          (Spec.map (CommRingCat.ofHom σ.toRingHom)).appTop) i = _
        rw [← Scheme.ΓSpecIso_inv_naturality]
        change (Scheme.ΓSpecIso (.of L)).inv (σ i) = _
        rw [hσ, map_neg]
      rw [this, sub_neg_eq_add]
      change IsUnit (i' + i')
      rw [← two_mul]
      exact h2'.mul (IsUnit.of_mul_eq_one (-i') (by rw [mul_neg, ← sq, hi', neg_neg]))
    have := nonempty_spec_field (k := L)
    obtain ⟨p⟩ := this
    exact ⟨m p, by
      have : p ∈ m ⁻¹ᵁ W := by rw [hm]; trivial
      exact this⟩
  have hpre : ∀ Φ : pullback ρ ρ ⟶ pullback f f, Φ ≫ pullback.fst f f = pullback.fst ρ ρ ≫ ψ.hom →
      Φ ≫ pullback.snd f f = pullback.snd ρ ρ ≫ ψ.hom → ¬ IsDominant Φ := by
    intro Φ h₁ h₂ hΦ
    obtain ⟨a, ha⟩ := Φ.denseRange.exists_mem_open W.isOpen hWne
    have : a ∈ Φ ⁻¹ᵁ W := ha
    rw [hW, Scheme.preimage_basicOpen_top, map_sub, ← appTop_comp_apply, ← appTop_comp_apply,
      h₁, h₂, ← hd, hA] at this
    exact this
  subst hρ
  exact hpre _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hdom

/-- Test (non-instance): `Spec ℚ(i) → Spec ℚ` is not rationally chain connected. -/
theorem not_isRationallyChainConnected_spec_gaussianRat :
    ¬ IsRationallyChainConnected (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ))))) :=
  not_isRationallyChainConnected_spec_of_sq_eq_neg_one _ root_sq_gaussianRat
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (-AdjoinRoot.root _) (by
      have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : Polynomial ℚ)
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one] at h ⊢
      rw [neg_sq]
      exact h)) (by simp) two_ne_zero_gaussianRat

/-- The point `Spec k` as a Fano variety: `n = 0`, `ω = 1 ∈ ⋀⁰ Ω_{k/k}`, `-K = 0`, `X` affine. -/
noncomputable def fanoDataSpecField : FanoData (𝟙 (Spec (.of k))) where
  dim := 0
  dim_eq := by rw [topologicalKrullDim_spec_field]; rfl
  form := exteriorPower.ιMulti _ 0 ![]
  form_ne_zero h := by
    have := congrArg Subtype.val h
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply] at this
    simp only [ZeroMemClass.coe_zero, one_ne_zero] at this
  antiCanonical := 0
  antiCanonical_mem := zero_mem _
  antiCanonical_spec x hx := absurd hx (coheight_spec_field_ne_one x)
  ample x := ⟨1, 0, ⊤, one_pos, zero_mem _, le_rfl,
    by simp only [Scheme.LinearlyEquivalent, smul_zero, sub_zero, zero_mem],
    isAffineOpen_top _, trivial, fun P ↦ by simp⟩

/-- Degenerate witness, every parameter concrete: the point `Spec ℚ` as a Fano variety (`n = 0`,
`ω = 1`, `-K = 0`); `fanoDataSpecField` at `k = ℚ`. -/
noncomputable def fanoDataSpecRat : FanoData (𝟙 (Spec (.of ℚ))) :=
  fanoDataSpecField

/-- Degenerate case: the point `Spec k` is Fano (`ω_X = 𝒪_X` is ample on an affine scheme); the
Fano datum, with its ample field, is built here. -/
theorem isFano_spec_field : IsFano (𝟙 (Spec (.of k))) :=
  ⟨inferInstance, inferInstance, geometricallyIntegral_id_spec_field, inferInstance, inferInstance,
    ⟨{ dim := 0
       dim_eq := by rw [topologicalKrullDim_spec_field]; rfl
       form := exteriorPower.ιMulti _ 0 ![]
       form_ne_zero := fun h ↦ by
         have := congrArg Subtype.val h
         rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply] at this
         simp only [ZeroMemClass.coe_zero, one_ne_zero] at this
       antiCanonical := 0
       antiCanonical_mem := zero_mem _
       antiCanonical_spec := fun x hx ↦ absurd hx (coheight_spec_field_ne_one x)
       ample := fun x ↦ ⟨1, 0, ⊤, one_pos, zero_mem _, le_rfl,
         by simp only [Scheme.LinearlyEquivalent, smul_zero, sub_zero, zero_mem],
         isAffineOpen_top _, trivial, fun P ↦ by simp⟩ }⟩⟩

/-- Degenerate case: the empty scheme is not Fano. -/
theorem not_isFano_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) : ¬ IsFano f := by
  rintro ⟨-, -, -, hX, -⟩
  exact not_nonempty_iff.mpr ‹IsEmpty X› hX.nonempty

/-- Every Fano datum on the point `Spec k` has degree `1`: `n = 0` and `-K = 0` are forced, and
`L(0) = k(Spec k) = k`, so the sequence `0! · h⁰(0) / t⁰` is constantly `1`. -/
theorem degree_spec_field (D : FanoData (𝟙 (Spec (.of k)))) : D.degree = 1 := by
  have hdim : D.dim = 0 := by
    have h := D.dim_eq
    rw [topologicalKrullDim_spec_field] at h
    exact_mod_cast h.symm
  have hK : ∀ x, D.antiCanonical x = 0 := fun x ↦ by
    by_contra h
    exact coheight_spec_field_ne_one x (D.antiCanonical_mem x h)
  unfold FanoData.degree
  refine (tendsto_const_nhds.congr fun t ↦ ?_).limUnder_eq
  rw [hdim, finrank_span_functionField_spec_field]
  · simp
  · intro g hg
    refine ⟨hg, fun x ↦ ?_⟩
    rw [hK x, Scheme.ord_eq_zero_of_coheight_neq_one (coheight_spec_field_ne_one x)]
    simp

/-- The point has degree `1` (`h⁰ − 1` would give `0`). -/
theorem degree_fanoDataSpecField : (fanoDataSpecField (k := k)).degree = 1 :=
  degree_spec_field _

/-- The degree depends on the Fano datum only through `-K`: two data on the same `X` with the same
anticanonical divisor (the forms `ω` may differ) have the same degree. -/
theorem degree_eq_of_antiCanonical_eq [IsIntegral X] [IsLocallyNoetherian X]
    {f : X ⟶ Spec (.of k)} (D₁ D₂ : FanoData f) (h : D₁.antiCanonical = D₂.antiCanonical) :
    D₁.degree = D₂.degree := by
  have hd : D₁.dim = D₂.dim := by
    have h1 := D₁.dim_eq
    rw [D₂.dim_eq] at h1
    exact_mod_cast h1.symm
  unfold FanoData.degree
  rw [h, hd]

/-- The degree depends only on the linear equivalence class of `-K`: if
`-K₁ - (-K₂) = div a`, multiplication by `aᵗ` maps `L(-tK₁)` onto `L(-tK₂)` `k`-linearly, so the
two sequences agree termwise (in particular the choice of `ω` does not matter). -/
theorem degree_eq_of_linearlyEquivalent [IsIntegral X] [IsLocallyNoetherian X]
    {f : X ⟶ Spec (.of k)} (D₁ D₂ : FanoData f)
    (h : X.LinearlyEquivalent D₁.antiCanonical D₂.antiCanonical) :
    D₁.degree = D₂.degree := by
  have hd : D₁.dim = D₂.dim := by
    have h1 := D₁.dim_eq
    rw [D₂.dim_eq] at h1
    exact_mod_cast h1.symm
  obtain ⟨a, ha, hK⟩ := exists_ord_eq_of_mem_principalDivisors h
  have hpow : ∀ (t : ℕ) (x : X), Scheme.ord (a ^ t) x = t * Scheme.ord a x := fun t x ↦ by
    induction t with
    | zero =>
      have h := Scheme.ord_mul (x := x) (one_ne_zero (α := X.functionField)) one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      omega
    | succ n ih =>
      rw [pow_succ, Scheme.ord_mul (pow_ne_zero n ha) ha, ih]
      push_cast
      ring
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  let _ : Algebra k X.functionField :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  have key : ∀ t : ℕ,
      Module.finrank k (Submodule.span k {g : X.functionField | g ≠ 0 ∧
        ∀ x, 0 ≤ (t : ℤ) * D₁.antiCanonical x + Scheme.ord g x}) =
      Module.finrank k (Submodule.span k {g : X.functionField | g ≠ 0 ∧
        ∀ x, 0 ≤ (t : ℤ) * D₂.antiCanonical x + Scheme.ord g x}) := fun t ↦ by
    have hat : a ^ t ≠ 0 := pow_ne_zero t ha
    have hinj : Function.Injective (LinearMap.mulLeft k (a ^ t)) :=
      fun x y hxy ↦ mul_left_cancel₀ hat hxy
    have himg : (LinearMap.mulLeft k (a ^ t)) '' {g : X.functionField | g ≠ 0 ∧
        ∀ x, 0 ≤ (t : ℤ) * D₁.antiCanonical x + Scheme.ord g x} =
        {g : X.functionField | g ≠ 0 ∧
          ∀ x, 0 ≤ (t : ℤ) * D₂.antiCanonical x + Scheme.ord g x} := by
      have hK' : ∀ x, D₁.antiCanonical x = D₂.antiCanonical x + Scheme.ord a x := fun x ↦ by
        have := hK x
        simp only [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply] at this
        omega
      ext g
      simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.mulLeft_apply]
      constructor
      · rintro ⟨g', ⟨hg', hle⟩, rfl⟩
        refine ⟨mul_ne_zero hat hg', fun x ↦ ?_⟩
        have := hle x
        rw [Scheme.ord_mul hat hg', hpow, ← sub_nonneg]
        rw [hK'] at this
        linarith
      · rintro ⟨hg, hle⟩
        refine ⟨(a ^ t)⁻¹ * g, ⟨mul_ne_zero (inv_ne_zero hat) hg, fun x ↦ ?_⟩,
          by rw [← mul_assoc, mul_inv_cancel₀ hat, one_mul]⟩
        have := hle x
        have hinv := Scheme.ord_mul (x := x) hat (inv_ne_zero hat)
        rw [mul_inv_cancel₀ hat, hpow] at hinv
        have hone := Scheme.ord_mul (x := x) (one_ne_zero (α := X.functionField)) one_ne_zero
        rw [one_mul] at hone
        rw [Scheme.ord_mul (inv_ne_zero hat) hg, hK']
        linarith
    rw [← himg, Submodule.span_image]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _))
  unfold FanoData.degree
  rw [hd]
  simp_rw [key]

namespace RationallyConnectedSanity.AffineLine

open Polynomial

variable (k)

/-- The affine line `Spec k[t]`. -/
noncomputable abbrev line : Scheme.{u} := Spec (.of k[X])

/-- Its structure morphism to `Spec k`. -/
noncomputable abbrev lineHom : line k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k[X]))

instance : Nonempty (⊤ : (line k).Opens) := ⟨⟨(⊥ : PrimeSpectrum k[X]), trivial⟩⟩

/-- Global sections of the line. -/
abbrev A : Type u := Γ(line k, ⊤)

/-- `k[t] ≃ Γ(Spec k[t], ⊤)`. -/
noncomputable def ψ : k[X] ≃+* A k :=
  (Scheme.ΓSpecIso (.of k[X])).symm.commRingCatIsoToRingEquiv

theorem topologicalKrullDim_line : topologicalKrullDim (line k) = 1 := by
  change topologicalKrullDim (PrimeSpectrum k[X]) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  rw [Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
  rfl

instance : IsPrincipalIdealRing (A k) :=
  IsPrincipalIdealRing.of_surjective (ψ k).toRingHom (ψ k).surjective

instance : IsFractionRing (A k) (line k).functionField :=
  functionField_isFractionRing_of_isAffineOpen (X := line k) ⊤ (isAffineOpen_top _)

/-- The function field `k(t)`. -/
abbrev K : Type u := (line k).functionField

/-- `k → Γ(Spec k[t], ⊤)` through the structure morphism. -/
noncomputable instance algA : Algebra k (A k) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (lineHom k).appTop).hom.toAlgebra

/-- `k → k(t)` as `FanoData` reads it. -/
noncomputable instance algK : Algebra k (K k) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (lineHom k).appTop ≫
    (line k).germToFunctionField ⊤).hom.toAlgebra

instance : IsScalarTower k (A k) (K k) := IsScalarTower.of_algebraMap_eq' rfl

theorem ψ_C (c : k) : ψ k (C c) = algebraMap k (A k) c := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k k[X]))
  have h' : (Scheme.ΓSpecIso (.of k)).inv ≫ (lineHom k).appTop =
      CommRingCat.ofHom (algebraMap k k[X]) ≫ (Scheme.ΓSpecIso (.of k[X])).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  change (Scheme.ΓSpecIso (.of k[X])).inv (C c) = _
  rw [RingHom.algebraMap_toAlgebra, h']
  rfl

theorem ψ_symm_algebraMap (c : k) : (ψ k).symm (algebraMap k (A k) c) = C c := by
  rw [← ψ_C, RingEquiv.symm_apply_apply]

/-- `d/dt` on `Γ(Spec k[t], ⊤)`, valued in `k(t)`. -/
noncomputable def δ : Derivation k (A k) (K k) :=
  Derivation.mk'
    { toFun a := algebraMap (A k) (K k) (ψ k (derivative ((ψ k).symm a)))
      map_add' a b := by simp
      map_smul' c a := by
        simp only [Algebra.smul_def, map_mul, ψ_symm_algebraMap, derivative_C_mul, ψ_C,
          RingHom.id_apply, ← IsScalarTower.algebraMap_apply] }
    (fun a b ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, derivative_mul, map_add,
        Algebra.smul_def, RingEquiv.apply_symm_apply]
      ring)

theorem δ_apply (a : A k) :
    δ k a = algebraMap (A k) (K k) (ψ k (derivative ((ψ k).symm a))) := rfl

instance : Algebra.FormallyEtale (A k) (K k) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (A k))

/-- `Ω_{k(t)/k} → k(t)`, `dg ↦ dg/dt`. -/
noncomputable def Λ₁ : Ω[K k⁄k] →ₗ[K k] K k :=
  ((δ k).liftKaehlerDifferential.liftBaseChange (K k)) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (A k) (K k)).symm.toLinearMap

/-- `d/dt` on `k(t)`. -/
noncomputable def Δ : Derivation k (K k) (K k) :=
  (Λ₁ k).compDer (KaehlerDifferential.D k (K k))

theorem Δ_apply (g : K k) : Δ k g = Λ₁ k (KaehlerDifferential.D k (K k) g) := rfl

theorem Δ_algebraMap (a : A k) : Δ k (algebraMap (A k) (K k) a) = δ k a := by
  rw [Δ_apply, Λ₁, LinearMap.comp_apply, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]

/-- The coordinate `t ∈ k(t)`. -/
noncomputable def t : K k := algebraMap (A k) (K k) (ψ k Polynomial.X)

theorem Δ_t : Δ k (t k) = 1 := by
  rw [t, Δ_algebraMap, δ_apply, RingEquiv.symm_apply_apply, derivative_X, map_one, map_one]

/-- `⋀¹ Ω_{k(t)/k} → k(t)`, `dg ↦ dg/dt`. -/
noncomputable def Λ : ⋀[K k]^1 (Ω[K k⁄k]) →ₗ[K k] K k :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.ofSubsingleton (K k) (Ω[K k⁄k]) (K k) (0 : Fin 1) (Λ₁ k))

theorem Λ_ιMulti (v : Fin 1 → Ω[K k⁄k]) :
    Λ k (exteriorPower.ιMulti (K k) 1 v) = Λ₁ k (v 0) := by
  rw [Λ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- The local ring `𝒪_{X,x}` inside `k(t)`. -/
noncomputable abbrev O (x : line k) : Subring (K k) :=
  (algebraMap ((line k).presheaf.stalk x) (K k)).range

/-- The prime of `Γ(Spec k[t], ⊤)` at `x`. -/
noncomputable abbrev P (x : line k) : Ideal (A k) :=
  ((isAffineOpen_top (line k)).primeIdealOf ⟨x, trivial⟩).asIdeal

noncomputable instance (x : line k) : Algebra (A k) ((line k).presheaf.stalk x) :=
  TopCat.Presheaf.algebra_section_stalk (line k).presheaf (U := ⊤) ⟨x, trivial⟩

instance (x : line k) : IsLocalization.AtPrime ((line k).presheaf.stalk x) (P k x) :=
  (isAffineOpen_top (line k)).isLocalization_stalk ⟨x, trivial⟩

instance (x : line k) : IsScalarTower (A k) ((line k).presheaf.stalk x) (K k) :=
  functionField_isScalarTower (line k) ⊤ ⟨x, trivial⟩

theorem algebraMap_mem_O (x : line k) (a : A k) : algebraMap (A k) (K k) a ∈ O k x :=
  ⟨algebraMap (A k) _ a, (IsScalarTower.algebraMap_apply _ _ _ a).symm⟩

theorem Δ_mem_O (x : line k) (y : (line k).presheaf.stalk x) :
    Δ k (algebraMap _ (K k) y) ∈ O k x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (P k x).primeCompl y
  set u := algebraMap ((line k).presheaf.stalk x) (K k)
    (IsLocalization.mk' ((line k).presheaf.stalk x) a s) with hu_def
  have hu : u * algebraMap (A k) (K k) s = algebraMap (A k) (K k) a := by
    rw [hu_def, IsScalarTower.algebraMap_apply (A k) ((line k).presheaf.stalk x) (K k) s,
      IsScalarTower.algebraMap_apply (A k) ((line k).presheaf.stalk x) (K k) a, ← map_mul,
      IsLocalization.mk'_spec]
  have hs0 : (s : A k) ≠ 0 := fun h ↦ s.2 (h ▸ (P k x).zero_mem)
  have hs : algebraMap (A k) (K k) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (A k) (K k))).mpr hs0
  have hunit := IsLocalization.map_units ((line k).presheaf.stalk x) s
  have hinv : (algebraMap (A k) (K k) s)⁻¹ ∈ O k x := by
    refine ⟨↑hunit.unit⁻¹, eq_inv_of_mul_eq_one_left ?_⟩
    rw [IsScalarTower.algebraMap_apply (A k) ((line k).presheaf.stalk x) (K k) s, ← map_mul,
      IsUnit.val_inv_mul, map_one]
  have hmem : u ∈ O k x := ⟨_, rfl⟩
  have hleib := (Δ k).leibniz u (algebraMap (A k) (K k) s)
  rw [hu, smul_eq_mul, smul_eq_mul] at hleib
  have : Δ k u = (Δ k (algebraMap (A k) (K k) a) - u * Δ k (algebraMap (A k) (K k) s)) *
      (algebraMap (A k) (K k) s)⁻¹ := by
    rw [hleib]
    field_simp
    ring
  rw [this, Δ_algebraMap, Δ_algebraMap, δ_apply, δ_apply]
  exact (O k x).mul_mem ((O k x).sub_mem (algebraMap_mem_O k x _)
    ((O k x).mul_mem hmem (algebraMap_mem_O k x _))) hinv

theorem P_ne_bot (x : line k) (hx : coheight x = 1) : P k x ≠ ⊥ := by
  intro h
  have h1 := ringKrullDim_stalk_eq_coheight x
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (P k x), h, Ideal.height_bot, hx] at h1
  exact zero_ne_one (WithBot.coe_injective h1)

theorem ord_nonneg_iff (x : line k) (hx : coheight x = 1) {g : K k} (hg : g ≠ 0) :
    0 ≤ Scheme.ord g x ↔ g ∈ O k x := by
  have : IsDiscreteValuationRing ((line k).presheaf.stalk x) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (A k) (P_ne_bot k x hx) _
  have : Ring.KrullDimLE 1 ((line k).presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  rw [Scheme.le_ord_iff hx hg]
  change ((Multiplicative.ofAdd (0 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤
    Ring.ordFrac ((line k).presheaf.stalk x) g ↔ _
  rw [ofAdd_zero, WithZero.coe_one]
  constructor
  · intro h
    by_contra hgO
    rcases ValuationRing.isInteger_or_isInteger ((line k).presheaf.stalk x) g with hi | hi
    · exact hgO hi
    obtain ⟨c, hc⟩ := hi
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact inv_ne_zero hg hc.symm
    by_cases hcu : IsUnit c
    · refine hgO ⟨↑hcu.unit⁻¹, ?_⟩
      rw [← inv_inv g, ← hc]
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, IsUnit.val_inv_mul, map_one])
    have h1 : 1 < Ring.ordFrac ((line k).presheaf.stalk x) (algebraMap _ (K k) c) :=
      lt_of_le_of_ne (Ring.ordFrac_ge_one_of_ne_zero hc0)
        (fun he ↦ hcu (Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing.mpr he.symm))
    rw [hc] at h1
    have h2 := lt_of_lt_of_le h1 (le_mul_of_one_le_left' h)
    rw [← map_mul, mul_inv_cancel₀ hg, map_one] at h2
    exact lt_irrefl _ h2
  · rintro ⟨c, rfl⟩
    have hc0 : c ≠ 0 := by rintro rfl; exact hg (map_zero _)
    exact Ring.ordFrac_ge_one_of_ne_zero hc0

/-- `d/dt` maps the `𝒪_{X,x}`-span of the `c • da`, `a, c ∈ 𝒪_{X,x}`, into `𝒪_{X,x}`. -/
theorem Λ_mem_O_of_mem_closure (x : line k) {η : ⋀[K k]^1 (Ω[K k⁄k])}
    (hη : η ∈ AddSubmonoid.closure {η | ∃ (c : (line k).presheaf.stalk x)
      (a : Fin 1 → (line k).presheaf.stalk x), η = algebraMap _ (K k) c •
        exteriorPower.ιMulti (K k) 1
          (fun i ↦ KaehlerDifferential.D k (K k) (algebraMap _ _ (a i)))}) :
    Λ k η ∈ O k x := by
  induction hη using AddSubmonoid.closure_induction with
  | mem η hη =>
    obtain ⟨c, a, rfl⟩ := hη
    rw [map_smul, Λ_ιMulti, ← Δ_apply, smul_eq_mul]
    exact (O k x).mul_mem ⟨c, rfl⟩ (Δ_mem_O k x (a 0))
  | zero => rw [map_zero]; exact (O k x).zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact (O k x).add_mem h₁ h₂

/-- The order condition on the affine line with `ω = dt`, `-K = 0`. -/
theorem dt_spec (x : line k) (hx : coheight x = 1) (g : K k) (hg : g ≠ 0) :
    g • exteriorPower.ιMulti (K k) 1 ![KaehlerDifferential.D k (K k) (t k)] ∈
      AddSubmonoid.closure {η | ∃ (c : (line k).presheaf.stalk x)
        (a : Fin 1 → (line k).presheaf.stalk x), η = algebraMap _ (K k) c •
          exteriorPower.ιMulti (K k) 1
            (fun i ↦ KaehlerDifferential.D k (K k) (algebraMap _ _ (a i)))} ↔
      0 ≤ Scheme.ord g x := by
  rw [ord_nonneg_iff k x hx hg]
  constructor
  · intro h
    have key := Λ_mem_O_of_mem_closure k x h
    rwa [map_smul, Λ_ιMulti, Matrix.cons_val_zero, ← Δ_apply, Δ_t, smul_eq_mul,
      mul_one] at key
  · rintro ⟨c, rfl⟩
    refine AddSubmonoid.subset_closure ⟨c, fun _ ↦ algebraMap (A k) _ (ψ k Polynomial.X), ?_⟩
    congr 2
    funext i
    rw [Fin.fin_one_eq_zero i, Matrix.cons_val_zero, ← IsScalarTower.algebraMap_apply]
    rfl

end RationallyConnectedSanity.AffineLine

section AffineLineModel

open RationallyConnectedSanity.AffineLine

variable (k)

/-- The ideal `(t)` of `Γ(𝔸¹_k, ⊤) ≅ k[t]`. -/
noncomputable def lineOriginIdeal : Ideal (A k) := Ideal.span {ψ k Polynomial.X}

theorem lineOriginIdeal_isMaximal : (lineOriginIdeal k).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X.map (ψ k))

/-- The origin `t = 0` of `𝔸¹_k`. -/
noncomputable def lineOrigin : line k :=
  (isAffineOpen_top (line k)).fromSpec ⟨lineOriginIdeal k, (lineOriginIdeal_isMaximal k).isPrime⟩

theorem P_lineOrigin : P k (lineOrigin k) = lineOriginIdeal k := by
  have h : (isAffineOpen_top (line k)).fromSpec
      ((isAffineOpen_top (line k)).primeIdealOf ⟨lineOrigin k, trivial⟩) =
      (isAffineOpen_top (line k)).fromSpec
        ⟨lineOriginIdeal k, (lineOriginIdeal_isMaximal k).isPrime⟩ :=
    (isAffineOpen_top (line k)).fromSpec_primeIdealOf ⟨lineOrigin k, trivial⟩
  exact congrArg PrimeSpectrum.asIdeal
    ((isAffineOpen_top (line k)).fromSpec.isOpenEmbedding.injective h)

/-- A point of `𝔸¹_k` whose prime contains `t` is the origin. -/
theorem eq_lineOrigin_of_mem (x : line k) (hx : ψ k Polynomial.X ∈ P k x) : x = lineOrigin k := by
  have heq : lineOriginIdeal k = P k x := (lineOriginIdeal_isMaximal k).eq_of_le
    (Ideal.IsPrime.ne_top inferInstance) ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  refine ((isAffineOpen_top (line k)).fromSpec_primeIdealOf ⟨x, trivial⟩).symm.trans ?_
  unfold lineOrigin
  congr 1
  exact PrimeSpectrum.ext heq.symm

theorem t_ne_zero : t k ≠ 0 := by
  rw [t, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (A k) (K k)),
    map_eq_zero_iff _ (ψ k).injective]
  exact Polynomial.X_ne_zero

theorem ord_one_line (x : line k) : Scheme.ord (1 : K k) x = 0 := by
  have h := Scheme.ord_mul (x := x) (one_ne_zero (α := K k)) one_ne_zero
  rw [one_mul] at h
  omega

/-- `t` is a unit away from the origin: `ord_x t = 0` for `x ≠ 0`. -/
theorem ord_t_of_ne (x : line k) (hx : x ≠ lineOrigin k) : Scheme.ord (t k) x = 0 := by
  by_cases hc : coheight x = 1
  swap
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hc _
  have hX : ψ k Polynomial.X ∉ P k x := fun h ↦ hx (eq_lineOrigin_of_mem k x h)
  have ht0 := t_ne_zero k
  have hunit : IsUnit (algebraMap (A k) ((line k).presheaf.stalk x) (ψ k Polynomial.X)) :=
    IsLocalization.map_units _ (⟨_, hX⟩ : (P k x).primeCompl)
  have hinv : (t k)⁻¹ ∈ O k x := by
    refine ⟨↑hunit.unit⁻¹, eq_inv_of_mul_eq_one_left ?_⟩
    rw [t, IsScalarTower.algebraMap_apply (A k) ((line k).presheaf.stalk x) (K k), ← map_mul,
      IsUnit.val_inv_mul, map_one]
  have h1 := (ord_nonneg_iff k x hc ht0).mpr (algebraMap_mem_O k x _)
  have h2 := (ord_nonneg_iff k x hc (inv_ne_zero ht0)).mpr hinv
  have h3 := Scheme.ord_mul (x := x) ht0 (inv_ne_zero ht0)
  rw [mul_inv_cancel₀ ht0, ord_one_line] at h3
  omega

/-- `-K = -div t = -ord_0(t) · [0]`. -/
noncomputable def lineAntiCanonical : AlgebraicCycle (line k) ℤ :=
  letI := Classical.decEq (line k)
  Function.locallyFinsuppWithin.single (lineOrigin k) (-Scheme.ord (t k) (lineOrigin k))

theorem lineAntiCanonical_apply (x : line k) :
    lineAntiCanonical k x = -Scheme.ord (t k) x := by
  classical
  unfold lineAntiCanonical
  rw [Function.locallyFinsuppWithin.single_apply]
  split_ifs with h
  · rw [h]
  · rw [ord_t_of_ne k x h, neg_zero]

/-- The origin is a point of codimension one (`𝒪_{𝔸¹,0}` is a discrete valuation ring). -/
theorem coheight_lineOrigin : coheight (lineOrigin k) = 1 := by
  have hne : P k (lineOrigin k) ≠ ⊥ := by
    rw [P_lineOrigin, lineOriginIdeal, ne_eq, Ideal.span_singleton_eq_bot,
      map_eq_zero_iff _ (ψ k).injective]
    exact Polynomial.X_ne_zero
  have : IsDiscreteValuationRing ((line k).presheaf.stalk (lineOrigin k)) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (A k) hne _
  have h1 := ringKrullDim_stalk_eq_coheight (lineOrigin k)
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h1
  exact_mod_cast h1.symm

/-- Sanity witness for the sign law of `-K`: `FanoData` on `𝔸¹_k` with the form `ω = t dt`, so that
`-K = -div(t dt) = -[0] ≠ 0`: the law `g ω ∈ ⋀¹ Ω_{𝒪_{X,x}/k} ↔ (-K)(x) ≤ ord_x g` is checked
with the sign of `-K` in play, and `-K` is ample (`-K - 0 = div(1/t)`, `X` affine). `𝔸¹_k` is not
proper, so this is Fano data, not a Fano variety (`ℙ¹_k`: `fanoDataP1` of the witness module). -/
noncomputable def fanoDataLineTDt : FanoData (lineHom k) where
  dim := 1
  dim_eq := by rw [topologicalKrullDim_line]; rfl
  form := t k • exteriorPower.ιMulti (K k) 1 ![KaehlerDifferential.D k (K k) (t k)]
  form_ne_zero h := by
    have h' := congrArg (Λ k) h
    rw [map_smul, Λ_ιMulti, map_zero, Matrix.cons_val_zero, ← Δ_apply, Δ_t, smul_eq_mul,
      mul_one] at h'
    exact t_ne_zero k h'
  antiCanonical := lineAntiCanonical k
  antiCanonical_mem x hx := by
    rw [lineAntiCanonical_apply, neg_ne_zero] at hx
    by_contra hc
    exact hx (Scheme.ord_eq_zero_of_coheight_neq_one hc _)
  antiCanonical_spec x hx g hg := by
    rw [smul_smul, dt_spec k x hx (g * t k) (mul_ne_zero hg (t_ne_zero k)),
      Scheme.ord_mul hg (t_ne_zero k), lineAntiCanonical_apply]
    constructor <;> intro <;> omega
  ample x := ⟨1, 0, ⊤, one_pos, zero_mem _, le_rfl, by
      unfold Scheme.LinearlyEquivalent Scheme.principalDivisors
      rw [zero_sub, one_smul]
      exact AddSubgroup.subset_closure ⟨t k, t_ne_zero k, fun y ↦ by
        simp [lineAntiCanonical_apply]⟩,
    isAffineOpen_top _, trivial, fun P ↦ by simp⟩

/-- Nondegeneracy of the model: `-K ≠ 0` (`t` vanishes at the origin, `ord_0 t ≠ 0`). -/
theorem fanoDataLineTDt_antiCanonical_ne_zero : (fanoDataLineTDt k).antiCanonical ≠ 0 := by
  intro h0
  have hK := congrArg (fun D : AlgebraicCycle (line k) ℤ ↦ D (lineOrigin k)) h0
  simp only [fanoDataLineTDt, lineAntiCanonical_apply, Function.locallyFinsuppWithin.coe_zero,
    Pi.zero_apply, neg_eq_zero] at hK
  have hc := coheight_lineOrigin k
  have ht0 := t_ne_zero k
  have h3 := Scheme.ord_mul (x := lineOrigin k) ht0 (inv_ne_zero ht0)
  rw [mul_inv_cancel₀ ht0, ord_one_line] at h3
  obtain ⟨c, hc'⟩ := (ord_nonneg_iff k _ hc (inv_ne_zero ht0)).mp (by omega)
  have hu : IsUnit (algebraMap (A k) ((line k).presheaf.stalk (lineOrigin k))
      (ψ k Polynomial.X)) := by
    refine IsUnit.of_mul_eq_one c (IsFractionRing.injective _ (K k) ?_)
    rw [map_mul, map_one, hc', ← IsScalarTower.algebraMap_apply, ← t]
    exact mul_inv_cancel₀ ht0
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ (P k (lineOrigin k)) _).mp hu
    (by rw [P_lineOrigin]; exact Ideal.subset_span rfl)

end AffineLineModel

/-- Sanity witness, every parameter concrete: `fanoDataLineTDt` over `ℚ` (`𝔸¹_ℚ`, `ω = t dt`,
`-K = -[0]`); not a model of a Fano variety (`𝔸¹` is not proper, `-K` is ample by affineness). -/
noncomputable def fanoDataLineTDtRat := fanoDataLineTDt ℚ

end AlgebraicGeometry
